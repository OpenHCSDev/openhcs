"""OpenHCS microscopy specializations of ArrayPipe authoring-context sections."""

from __future__ import annotations

from arraypipe.agent.services.default_authoring_sections import (
    CustomFunctionRuntimeContext,
    PipelineAuthoringRulesContext,
    SourceBindingWorkflowContext,
    UiVisibleWorkflowContext,
)
from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.services.authoring_context_service import (
    AgentAuthoringContextService,
    AuthoringContextSection,
    StaticAuthoringContextSection,
)
from arraypipe.agent.services.default_authoring_sections import (
    CustomFunctionRulesSection as ArrayPipeCustomFunctionRulesSection,
    DebuggingWorkflowSection as ArrayPipeDebuggingWorkflowSection,
    FirstUseOrientationSection as ArrayPipeFirstUseOrientationSection,
    PipelineSystemModelSection as ArrayPipePipelineSystemModelSection,
)
from arraypipe.authoring.session.operations.datasets import ShowLiveResults
from arraypipe.dataset_sources.source import DatasetSource
from formbridge.bridge.identities import UiLiveOverviewStateSurfaceIdentityDeclaration

import openhcs.agent.capabilities  # noqa: F401  (registers OpenHCS capabilities referenced by sections)
from dataclasses import replace
from arraypipe.agent.authoring_context_declarations import (
    AuthoringContextDeclaration,
    AuthoringContextRoute,
)
from arraypipe.agent.services.default_authoring_sections import (
    CustomFunctionAuthoringContext as ArrayPipeCustomFunctionAuthoringContext,
    DebuggingAuthoringContext as ArrayPipeDebuggingAuthoringContext,
    FirstUseAuthoringContext as ArrayPipeFirstUseAuthoringContext,
    HeadlessExecutionAuthoringContext as ArrayPipeHeadlessExecutionAuthoringContext,
    ObjectStateEditingAuthoringContext as ArrayPipeObjectStateEditingAuthoringContext,
    PipelineAuthoringContext as ArrayPipePipelineAuthoringContext,
    PipelineSystemModelContext,
    UiVisibleWorkflowAuthoringContext as ArrayPipeUiVisibleWorkflowAuthoringContext,
)
from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget
from openhcs.agent.services.architecture_projection_topics import (
    CellProfilerTranslationArchitectureTopic,
)

from enum import Enum
from typing import Self


class ImageQaPrecondition(Enum):
    """Evidence required before a reported miss can justify parameter tuning."""

    RAW_BIOLOGICAL_CONTRACT = (
        "record stain targets; inspect every raw channel at identical native "
        "coordinates under full, moderate, and dim windows, then the composite; freeze "
        "a raw-only ledger of plausible objects, processes, ambiguities, and debris. "
        "DAPI supports a nuclear anchor, broader colocalised process-channel signal a "
        "soma, and thin continuous signal from that soma a neurite; brightness, labels, "
        "or proximity alone prove none, and nucleus count is not cell count. Before "
        "splitting a lobed nucleus, inspect a less-saturated window and require multiple "
        "independently supported nuclear intensity centres; outline shape alone does not "
        "prove multiple nuclei"
    )
    EARLIEST_FAILED_DEPENDENCY = (
        "review nuclear anchors, somata, candidates, rooted paths, and ownership in "
        "dependency order; stop downstream tuning at the earliest failure. If final "
        "masks cannot distinguish response, threshold, split, or size rejection, expose "
        "typed intermediates before changing parameters. Seed hysteresis can discard a "
        "dim component despite local response; compare pre/post-seed candidates first. "
        "Disabling it is a diagnostic ablation, not acceptance: require rooted recovery "
        "without added background at the same coordinates"
    )
    VALIDATION_EXPOSURE = (
        "record which fields informed pipeline or parameter decisions; a field "
        "used for tuning is development evidence even if its directory says "
        "held-out. Preserve treatment blinding separately from the development "
        "split; select an untouched validation reserve before freezing, or report "
        "that only development validation is available"
    )
    CURRENT_OUTPUT_CONCORDANCE = (
        "localize the reported view to source coordinates and reproduce it from "
        "the current raw and output artifacts"
    )
    IDENTICAL_COORDINATES = (
        "compare raw, source, candidate, rooted, and owner views at identical "
        "coordinates"
    )
    NESTED_MASK_STAGE_ATTRIBUTION = (
        "attribute the miss with nested masks before changing a semantic gate"
    )
    FIXED_COORDINATE_STAGE_MONTAGE = (
        "render raw signal, candidate skeleton, rooted result, and candidate-only "
        "residual side by side at fixed coordinates"
    )
    DECLARATION_SCOPE = (
        "apply dataset-specific sensitivity through the pipeline declaration, "
        "not by changing the shared engine default"
    )
    SOURCE_LAYOUT_CONTRACT = (
        "verify that the routed source rank and channel-axis semantics satisfy the "
        "declared callable contract; when a color axis is not a biological plane "
        "axis, collapse it explicitly with a registered typed transform before "
        "segmentation"
    )
    VIEWER_FILE_AXIS_PROJECTION = (
        "when streaming an existing image file for QA, derive color-channel semantics "
        "from the physical container before viewer dispatch and refuse undeclared "
        "non-spatial axes; never infer a biological plane axis from array rank"
    )
    SOURCE_LAYOUT_SPLIT_REPRESENTATIVENESS = (
        "before public authoring, derive source carrier, rank, dtype, and channel-axis "
        "contract classes for development and held-out inputs without opening hidden "
        "labels or scoring references; require every held-out layout class to be "
        "represented in development or declared unsupported before pipeline freeze"
    )
    MIXED_COLOR_CARRIER_NORMALIZATION = (
        "when one biological plane may arrive in either grayscale or RGB containers, "
        "declare NamedSourceBinding(load_as_monochrome=True) at the source boundary; "
        "do not apply unconditional color_to_gray downstream"
    )
    EXHAUSTIVE_SOURCE_CARRIER_INVENTORY = (
        "inventory every selected source through its registered image-file header "
        "semantics before authoring or execution; report distinct declared carrier "
        "classes and refuse unknown or unreadable headers rather than sampling files "
        "or inferring layout from array rank"
    )

class ImageQaEvidenceRule(Enum):
    """Auditable evidence rules applied before accepting image-analysis QA."""

    ROUTED_PAYLOAD_PERCENTILES = (
        "derive live-view percentile limits from real routed payload values at the "
        "selected semantic coordinates, excluding sparse display padding"
    )
    MULTIPLE_WINDOWS = (
        "inspect the same source coordinates under multiple declared weak and strong "
        "percentile windows"
    )
    FIXED_COORDINATE_MULTI_WINDOW = (
        "preserve each percentile pair with its applied numeric limits while keeping "
        "raw/result coordinates, crop, scale, and overlay identical"
    )
    ROUTE_LOCAL_VIEWER_IDENTITY = (
        "aggregate viewer indices are not necessarily a route-local semantic "
        "coordinate because routes can have distinct component domains and axis "
        "offsets; derive navigation from the target route's typed component values "
        "and positional indices, then re-read viewer state"
    )
    REJECT_INVALID_CAPTURE = (
        "reject a black, empty, stale, or mismatched capture when its active route, "
        "component values, or routed payload identity do not match the intended evidence"
    )
    SPATIAL_PREPROCESSING_REGRESSION = (
        "before tuning, choose distributed bright/dim, centre/edge and sparse/dense "
        "witnesses. Distinguish additive background, multiplicative shading and "
        "biology rather than fitting one crop. Compare raw, correction field or "
        "denoising residual, processed image and result at identical coordinates. "
        "Assess local gains and remote misses, merges, faint-signal loss and "
        "unsupported background against the declared claim criteria, not aesthetics"
    )
    DEVELOPMENT_REPAIR_CONTINUATION = (
        "a rejected development candidate is a preserved comparison checkpoint, not "
        "a terminal analysis or accepted recipe. Select the next discriminating "
        "repair from observed raw/intermediate failures, rerun under the existing "
        "authorization and resource budget, and review a regression control. Stop "
        "only at the declared budget or a concrete unresolved information, contract, "
        "permission, or resource boundary; keep reference answers sealed"
    )
    AUTONOMY_INTERVENTION_PROVENANCE = (
        "retain human biological hints, parameter corrections and per-candidate "
        "coaching as interventions. Assisted development is not an uncoached "
        "autonomous evaluation. For a fresh blind evaluation freeze the harness "
        "and skill first, provide the task brief and authorized images without "
        "worked answers or prior trial conclusions, and include failures and "
        "abstentions in the evaluation rather than reporting selected successes"
    )
    SPARSE_DIAGNOSTIC_LOCALIZATION = (
        "for a sparse diagnostic mask, use its viewer-reported exact nonzero bounds "
        "and bounded example coordinates to navigate to evidence before judging a "
        "full-field capture where one-pixel structures may be subpixel"
    )
    DURABLE_ARTIFACT_EXISTENCE = (
        "before freezing, verify every claimed durable label or measurement path exists "
        "and preserves the typed artifact identity rather than inferring persistence "
        "from a streamed viewer payload"
    )
    LABEL_CARDINALITY_AND_CONTAINMENT = (
        "reconcile source and target label cardinality, same-identity containment, "
        "foreground fraction, and per-object area distributions; equal counts alone "
        "do not establish spatial concordance"
    )
    FINAL_TOPOLOGY_REWRITE_ACCOUNTING = (
        "when final topology both removes and introduces trace pixels, compare the "
        "dropped mask, added mask, shared crossing-core mask, and owner identities at "
        "the same raw coordinates; net pixel-count change is not evidence of pruning"
    )
    ROUND_OBJECT_SOURCE_LINEAGE = (
        "for apparent nuclear over-segmentation, compare raw stain with "
        "round_object_prefilter, round_object_accepted, "
        "round_object_weak_core_candidates, "
        "round_object_adjacent_satellite_candidates, and round_object_widths at "
        "fixed coordinates. Use source_component_label and "
        "source_component_output_count to distinguish a separate threshold-stage "
        "component from a watershed split. Never globally reject weak-core objects: "
        "reject only an adjacent weak fragment while preserving isolated faint objects "
        "and multi-centre controls"
    )

class ReferenceEvidenceRule(Enum):
    """How external references constrain, but do not replace, spatial QA."""

    COUNT_INFORMS_ADMISSION = (
        "use reference counts to investigate admission, not as an exact-match "
        "requirement for imperfect annotations"
    )
    COUNT_DOES_NOT_PROVE_IDENTITY = (
        "treat count agreement as diagnostic evidence, not proof that the same "
        "objects were detected; count disagreement alone does not reject the analysis"
    )
    IDENTITY_REQUIRES_SPATIAL_CORRESPONDENCE = (
        "require coordinates, labels, or annotations before claiming object identity"
    )
    AGGREGATE_DOES_NOT_PROVE_PER_OBJECT_COMPLETENESS = (
        "treat aggregate measurement agreement as insufficient evidence of per-object "
        "trace completeness"
    )
    VALUE_ONLY_ASSIGNMENT_IS_DIAGNOSTIC = (
        "use value-only object assignment to prioritise review, never to establish "
        "spatial identity"
    )

class SeededSegmentationRule(Enum):
    """Identity evidence for primary-seed to secondary-object segmentation."""

    LABEL_ID_BIJECTION = (
        "require the primary-seed and secondary-object label-ID sets to be identical; "
        "equal object counts alone do not prove seed identity conservation"
    )
    SAME_ID_CONTAINMENT = (
        "verify that every primary-seed pixel lies inside the secondary mask carrying "
        "the same label ID"
    )

class ThinStructureContinuationConstraint(Enum):
    """Evidence required before extending a rooted thin structure."""

    TERMINAL_DIRECTION = "aligned with the existing terminal direction"
    BODY_EXCLUSION = "outside the accepted source-object or body neighborhood"
    LOCAL_SIGNAL_SUPPORT = "supported by the declared local-response gate"
    BOUNDED_GAP = "bounded by a declared physical-width-derived gap"
    OWNER_CONSISTENCY = "contained within one owner region without a foreign crossing"

class SignalTransformConstraint(Enum):
    """Evidence required when preprocessing is used to reveal faint signal."""

    TARGET_CHANNEL_ONLY = "transform only the declared target or process channel"
    REFERENCE_CHANNEL_IDENTITY = (
        "prove that source, nuclear, and other reference channels remain unchanged"
    )
    ONE_PARAMETER_PER_ATTEMPT = "change one transform parameter per diagnostic attempt"
    SAME_COORDINATE_DELTA = (
        "compare added and removed rooted paths at identical source coordinates"
    )
    ROOTED_RECOVERY = "require recovered signal-supported rooted continuity rather than aggregate growth"
    FRAGMENTATION_CONTROL = (
        "assess gains alongside unsupported background or topology fragmentation "
        "against the declared claim criteria"
    )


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



class CellProfilerTranslationContext(AuthoringContextDeclaration):
    """Sections that bridge CellProfiler concepts into OpenHCS concepts."""

class ExampleCorpusContext(AuthoringContextDeclaration):
    """Sections that point agents at checked-in examples first."""

class ImageAnalysisWorkflowContext(AuthoringContextDeclaration):
    """Sections that own image-analysis assembly and validation guidance."""

class FolderOnboardingContext(AuthoringContextDeclaration):
    """Sections for taking a user from an image folder to a validated setup."""

class DomainExpertAssistedSetupContext(AuthoringContextDeclaration):
    """Sections for serving a domain expert who wants autonomous setup."""

class ViewerReviewContext(AuthoringContextDeclaration):
    """Sections for image, payload, and ROI review through viewer tools."""

class FirstUseAuthoringContext(ArrayPipeFirstUseAuthoringContext):
    __replaces_registered__ = ArrayPipeFirstUseAuthoringContext
    route = AuthoringContextRoute(
        title="Choose an OpenHCS workflow",
        use_when=(
            "you are starting or resuming work and need to choose the OpenHCS "
            "state owner or next workflow"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_architecture_quick_start"),
        ),
    )

class UiVisibleWorkflowAuthoringContext(ArrayPipeUiVisibleWorkflowAuthoringContext):
    __replaces_registered__ = ArrayPipeUiVisibleWorkflowAuthoringContext
    route = AuthoringContextRoute(
        title="Work in the running desktop UI",
        use_when=(
            "the user asks to open, show, continue, or edit work in the visible "
            "OpenHCS desktop"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_basic_interface"),
            KnowledgeBaseDocumentTarget("openhcs_code_ui_editing"),
        ),
    )

class DomainExpertAssistedSetupAuthoringContext(DomainExpertAssistedSetupContext):
    kind = "domain_expert_assisted_setup"
    route = AuthoringContextRoute(
        title="Set up a workflow from biological intent",
        use_when=(
            "a domain expert describes the experiment and expected result but wants "
            "the agent to handle OpenHCS mechanics"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_domain_expert_onboarding"),
            KnowledgeBaseDocumentTarget("openhcs_example_corpus_map"),
        ),
    )

class FolderOnboardingAuthoringContext(
    SourceBindingWorkflowContext,
    ExampleCorpusContext,
    FolderOnboardingContext,
):
    kind = "folder_onboarding"
    route = AuthoringContextRoute(
        title="Inspect and onboard image data",
        use_when=(
            "the task starts from a local plate, image folder, or rich image "
            "container and does not require visible UI ownership"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_image_sources"),
            KnowledgeBaseDocumentTarget("openhcs_source_model"),
            KnowledgeBaseDocumentTarget("openhcs_example_corpus_map"),
            KnowledgeBaseDocumentTarget("openhcs_official30_benchmark_recipes"),
        ),
    )

class PipelineAuthoringContext(
    ArrayPipePipelineAuthoringContext,
    ExampleCorpusContext,
):
    __replaces_registered__ = ArrayPipePipelineAuthoringContext
    route = replace(
        ArrayPipePipelineAuthoringContext.require_route(),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_configuration_reference"),
            KnowledgeBaseDocumentTarget("openhcs_data_dimensions"),
            KnowledgeBaseDocumentTarget("openhcs_function_patterns"),
            KnowledgeBaseDocumentTarget("openhcs_processing_semantics"),
            KnowledgeBaseDocumentTarget("openhcs_artifact_contract_system"),
            KnowledgeBaseDocumentTarget("openhcs_official30_benchmark_recipes"),
        ),
    )

class ImageAnalysisWorkflowAuthoringContext(ImageAnalysisWorkflowContext):
    kind = "image_analysis_workflow"
    route = AuthoringContextRoute(
        title="Design and validate an image-analysis workflow",
        use_when=(
            "an analysis needs multisite assembly, registration, normalisation, "
            "mosaic quality control, segmentation review, or image-result provenance"
        ),
        knowledge_targets=(
            IMAGE_ANALYSIS_QA_CLAIM_SCOPE_TARGET,
            KnowledgeBaseDocumentTarget("openhcs_example_corpus_map"),
            KnowledgeBaseDocumentTarget("openhcs_data_dimensions"),
            KnowledgeBaseDocumentTarget("openhcs_function_patterns"),
            KnowledgeBaseDocumentTarget("openhcs_processing_semantics"),
            KnowledgeBaseDocumentTarget("openhcs_viewer_management"),
        ),
    )

class CustomFunctionAuthoringContext(ArrayPipeCustomFunctionAuthoringContext):
    __replaces_registered__ = ArrayPipeCustomFunctionAuthoringContext
    route = replace(
        ArrayPipeCustomFunctionAuthoringContext.require_route(),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_custom_functions"),
            KnowledgeBaseDocumentTarget("openhcs_custom_function_management"),
            KnowledgeBaseDocumentTarget("openhcs_artifact_contract_system"),
            KnowledgeBaseDocumentTarget("openhcs_custom_function_workflow"),
        ),
    )

class HeadlessExecutionAuthoringContext(
    ArrayPipeHeadlessExecutionAuthoringContext,
    ViewerReviewContext,
):
    __replaces_registered__ = ArrayPipeHeadlessExecutionAuthoringContext
    route = replace(
        ArrayPipeHeadlessExecutionAuthoringContext.require_route(),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_pipeline_compilation_system"),
            KnowledgeBaseDocumentTarget("openhcs_runtime_value_system"),
            KnowledgeBaseDocumentTarget("openhcs_measurement_equivalence"),
        ),
    )

class DebuggingAuthoringContext(ArrayPipeDebuggingAuthoringContext):
    __replaces_registered__ = ArrayPipeDebuggingAuthoringContext
    route = replace(
        ArrayPipeDebuggingAuthoringContext.require_route(),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_pipeline_debugging"),
            KnowledgeBaseDocumentTarget("openhcs_pipeline_compilation_system"),
            KnowledgeBaseDocumentTarget("openhcs_runtime_value_system"),
            KnowledgeBaseDocumentTarget("openhcs_artifact_contract_system"),
        ),
    )

class ViewerReviewAuthoringContext(ViewerReviewContext):
    kind = "viewer_review"
    route = AuthoringContextRoute(
        title="Validate results in a managed viewer",
        use_when=(
            "execution produced images, labels, or ROIs that need bounded visual "
            "and structured validation"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_viewer_management"),
            KnowledgeBaseDocumentTarget("openhcs_biological_image_analysis_evidence"),
            KnowledgeBaseDocumentTarget("openhcs_viewer_qa"),
            IMAGE_ANALYSIS_QA_CLAIM_SCOPE_TARGET,
        ),
    )

class ObjectStateEditingAuthoringContext(ArrayPipeObjectStateEditingAuthoringContext):
    __replaces_registered__ = ArrayPipeObjectStateEditingAuthoringContext
    route = replace(
        ArrayPipeObjectStateEditingAuthoringContext.require_route(),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_code_ui_editing"),
            KnowledgeBaseDocumentTarget("openhcs_code_ui_interconversion"),
        ),
    )

class CellProfilerTranslationAuthoringContext(
    CellProfilerTranslationContext,
    ExampleCorpusContext,
    PipelineSystemModelContext,
):
    kind = "cellprofiler_translation"
    route = AuthoringContextRoute(
        title="Translate or validate a CellProfiler workflow",
        use_when=(
            "the intent begins with a .cppipe, CellProfiler module vocabulary, or "
            "an exact parity claim"
        ),
        knowledge_targets=(
            KnowledgeBaseDocumentTarget("openhcs_cellprofiler_interop"),
            KnowledgeBaseDocumentTarget("openhcs_official30_benchmark_recipes"),
        ),
    )



class OpenHCSPipelineSystemModelSection(ArrayPipePipelineSystemModelSection):
    __replaces_registered__ = ArrayPipePipelineSystemModelSection

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        base = super().render(service)
        return (
            base
            + "\n- Microscopy specialization: pipeline well filters constrain the execution domain, step well-filter specializations inherit that scope unless overridden, and viewer/checkpoint filters narrow their own emission or persistence (a path-planning override must not leak into viewer filtering). CellProfiler uses this exact same model: setup modules contribute source bindings and executable modules become ordinary FunctionStep declarations."
        )


class CellProfilerTranslationBridgeSection(
    AuthoringContextSection,
    CellProfilerTranslationContext,
):
    section_id = "cellprofiler_translation_bridge"

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        del service
        topic = CellProfilerTranslationArchitectureTopic()
        concept_lines = "\n".join(f"- {concept}" for concept in topic.concepts_text)
        note_lines = "\n".join(
            f"- {note}" for note in topic.application_translation_notes_text
        )
        return f"""=== CELLPROFILER MENTAL MODEL BRIDGE ===
- If you know CellProfiler, use that model first: CellProfiler compatibility is integrated into OpenHCS compilation and runtime through source bindings, FunctionStep declarations, artifact contracts, runtime values, materialization, and measurements.
- Use CellProfiler examples and .cppipe files to understand the biological intent, module order, named images/objects, measurements, and expected artifacts; then compile and validate the OpenHCS projection with artifact-plan, runtime, and viewer/inventory tools.
- Detailed architecture topic: {agent_capabilities.explain_architecture.name} with topic_id="cellprofiler_translation".
{concept_lines}
{note_lines}"""


class CustomFunctionRuntimeSection(
    AuthoringContextSection,
    CustomFunctionRuntimeContext,
):
    section_id = "custom_function_runtime"

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        del service
        return f"""=== CUSTOM FUNCTIONS AND RUNTIME OUTPUTS ===
- Custom functions are registry functions used inside FunctionStep.func patterns: callable, (callable, kwargs), list chains, or component/group keyed patterns.
- A reviewed custom function becomes an ordinary registry-described callable; it does not create a separate pipeline mechanism. If {agent_capabilities.search_functions.name} has no contract-compatible implementation for an intended operation, use this route, register the callable, then describe its reflected contract before composing it.
- CLAHE, median denoising, background subtraction, and flat-field correction are example preprocessing intents, not a promised built-in catalog. Implement only the missing operation, keep it backend-agnostic at the pipeline boundary, and let its memory decorator, ProcessingContract, and artifact declarations state compatibility.
- Dict patterns are routed by processing_config.group_by; list and single-callable patterns apply the same callable chain to each grouped 3D array.
- processing_config.variable_components are the axes stacked into each callable input array; group_by groups the remaining 3D arrays and only selects callable branches for dict patterns.
- Memory decorators such as @numpy define runtime memory conversion; FunctionStep processing_config defines grouping, axes, and input source.
- Declare outputs with typed ArtifactSpec values. The decorator owns their input/output role. MeasurementsArtifactType receives schema-bearing ColumnarRows; ObjectLabelsArtifactType receives complete integer label arrays and may use segmentation_mask_rois for materialization.
- Path-bearing topology belongs in one SpatialGraphArtifactType output whose SpatialGraph nodes, edges, and scalar features are authoritative. A directed morphology forest can materialize through SWCOptions while SpatialGraphROIOptions projects those same paths and features to Napari; do not reduce graph semantics to a mask or rebuild them in viewer code.
- Artifact graph planning owns output names, sidecar results, materialization intent, and downstream artifact inputs; do not encode those as ad hoc files or hidden globals. Request the viewer-review context only after execution produces artifacts to inspect."""


class SourceBindingWorkflowSection(
    AuthoringContextSection,
    SourceBindingWorkflowContext,
):
    section_id = "source_binding_workflow"

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        del service

        handler_lines: list[str] = []
        for source_format, handler_type in DatasetSource.__registry__.items():
            role = handler_type.source_selection_role()
            if role.owns_declared_file_ingestion:
                binding_role = "bindings own ingestion and semantic naming"
            elif handler_type.projects_declared_source_bindings():
                binding_role = "bindings may select/name handler-emitted planes"
            else:
                binding_role = "handler does not project declared bindings"
            handler_lines.append(
                f"- {source_format}: role={role.role_name}; {binding_role}. "
                f"{handler_type.source_selection_guidance()}"
            )
        registered_handlers = "\n".join(handler_lines)

        return f"""=== SOURCE-BINDING WORKFLOW ===
=== REGISTERED INGESTION OWNERS (LIVE REGISTRY) ===
{registered_handlers}
- Selection rule: prefer a format-specific owner only when its declaration-owned detection/subset policy accepts the source. Auto-detection commonly requires complete vendor metadata. When plate inspection reports format_specific_handler_candidates, read the live handler guidance: some owners permit explicit partial exports, while owners that require their complete detection contract leave loose ordinary files to SourceBindingsSource with explicitly declared semantics.
- Separate ingestion ownership from semantic source selection. A recognized HCS layout keeps its format-specific microscope handler; CZI, OME-TIFF, and other supported rich containers use the broad Bio-Formats/store handler only when no stronger registered format-specific owner matches. SourceBindingsConfig may then name or select exact planes only when that handler declares projection support; it does not open the container or replace the handler.
- SourceBindingsSource is the microscope-independent ingestion fallback for arbitrary image folders and unsupported layouts. If auto-detection does not recognize a folder but SourceBindingsConfig is non-empty, OpenHCS selects that nominal handler and projects the declared TIFF, PNG, JPEG, or other registered ordinary files; do not force structured CZI/OME data through this fallback.
- Start by inventorying and sampling real files. Use typed SourceFilterClause values to bound the source universe, MetadataExtractionRule named regex captures to declare well/site/channel/Z/time metadata, and NamedSourceBinding selectors plus component_identity to give semantic aliases such as DNA or GFP.
- The pipeline-level pipeline_config.source_bindings_config declares the full named physical source universe and the inputs consumed by the nominal handler projection: discovery filters, metadata, cross-alias matching, grouping metadata, stack components, explicit planes, and imported metadata tables. It may correctly contain Hoechst channel 1, MAP2 channel 2, and SMI312 channel 4. FunctionStep.source_bindings is the resolved step-local subset and order: at PIPELINE_START, an omitted value inherits that full pipeline order, while an explicit enabled step config selects and reorders a subset instead of consuming only the previous main-flow result.
- source_stack_components describe axes physically contained inside each selected file/store payload. Do not declare SITE or another source-stack axis for separate ordinary 2-D files; give those files component identities and use processing_config.variable_components to assemble the selected files into a callable stack.
- Keep three layers separate: the full pipeline source universe, the resolved/compiled ordered per-step binding plan, and the callable stack assembled according to variable_components. Callable channel indices are zero-based positions in that per-step assembled stack, not physical microscope CHANNEL values. If the step plan orders (SMI312 channel 4, Hoechst channel 1) with variable_components=CHANNEL, use callable positions 0 and 1. Source provenance remains channel 4 and channel 1, and route provenance retains those declared values when the output carries them.
- The simplest canonical MetaXpress neurite step omits the step subset, inherits (Hoechst channel 1, MAP2 channel 2, SMI312 channel 4), sets input_source=PIPELINE_START and variable_components=[CHANNEL], and uses nuclear index 0, cell-body index 1, and neurite index 2. This is the compact preset's scientifically preferred Hoechst/MAP2/SMI312 model. A two-plane (SMI312, Hoechst) subset with neurite index 0 and nuclear index 1 is only the legacy shared-signal model where cell bodies are intentionally detected from SMI312 too; it is not equivalent to MAP2-seeded analysis. Retain MAP2 whenever it owns the bodies. The generic compiler regression protects any explicit ordered primary-plane subset for an implicit-main-flow callable; it is not a MetaXpress channel map.
- variable_components=[CHANNEL] assembles that stack. group_by=CHANNEL does not: group_by partitions an already assembled value and routes dictionary patterns. Because the MetaXpress callable is non-dictionary and CHANNEL already owns its assembled axis, the overlap is redundant and compilation normalizes group_by to Ungrouped.
- Step source subsets/reordering select or re-enter original declared sources, especially at PIPELINE_START or a deliberate source branch. They do not reinterpret a previous-step output after stitching, Z/channel projection, or filtering changes its axes/cardinality. Follow current artifact provenance plus the downstream variable_components declaration; group_by then partitions that already assembled value.
- Source bindings compile into a source universe, per-step binding plans, and a virtual workspace. Query projected virtual paths and source_metadata rather than treating physical filenames, decoders, or storage backends as the pipeline ABI. Source-satisfied typed artifact inputs do not require invented runtime producer plans.
- Validate on representative files: inspect the full pipeline source workspace, then the resolved FunctionStep.source_bindings subset/order, then CompiledSourceBindingPlan.bindings, runtime-matched files, and current viewer routes. An unexpectedly empty compiled step plan when two bindings were selected explains why all three universe planes may flow. Do not guess a third callable index: use {agent_capabilities.get_viewer_window_payloads.name} to compare the current execution's layer/payload route keys and physical component values. MAP2 channel 2 is valid in the source workspace; it is a leaked source only on a current route for a step whose resolved/compiled plan selects SMI312 and Hoechst. A route from another submission or a step that selects MAP2 is different evidence. Conflicts and missing required aliases must be fixed in the declarations, never hidden by fallback matching.
- Through MCP, reflect PipelineConfig first. Config patches can construct the nested typed source_bindings_config; reviewed Python/code-document flows can express the full model. Use UI code documents when the running GUI must own the state, or reviewed pipeline source for an exposed headless route. Do not pass ad hoc source_bindings dictionaries or invent field names from stale examples."""


class ExampleCorpusSection(AuthoringContextSection, ExampleCorpusContext):
    section_id = "example_corpus"

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        del service
        return f"""=== EXAMPLE CORPUS FIRST ===
- Search with {agent_capabilities.search_knowledge.name} for the biological task plus "OpenHCS Python" or "official30 recipe" before inventing source bindings or pipeline structure; follow the returned document_id and section_id rather than guessing a case name.
- The official30 knowledge target listed below is the broad current corpus. Each exact <case>-openhcs-python section is generated lazily through the public CellProfiler importer and defines PipelineConfig plus FunctionStep declarations; retrieve only the matching section with a max_chars bound large enough for the source, and require truncated=false before validating or applying it.
- The example-corpus-map target identifies current native presets and the first-class validated CellProfiler/Official30 benchmark corpus, distinct from older debug or migration scripts.
- Begin with the closest validated Official30 or native OpenHCS benchmark example, then inspect its document/section ID, native reference, settings, input/channel assumptions, and case-specific parity evidence. Benchmark parity validates the tested reference scope; it does not establish raw-plus-overlay biological acceptance after transfer to a new assay. Preserve that evidence tier and known failure modes when adapting the pipeline.
- Treat structured source or conversion errors as authoritative. Do not substitute stale checked-in scripts or raw .cppipe text when an exact generated section is unavailable."""


class PipelineRulesSection(
    AuthoringContextSection,
    PipelineAuthoringRulesContext,
):
    section_id = "pipeline_rules"

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        del service
        return f"""=== PIPELINE AUTHORING WORKFLOW ===
- Search {agent_capabilities.search_functions.name} from the user's biological or processing intent, then call {agent_capabilities.describe_function.name} for each candidate before supplying non-default parameters. Do not start from an arbitrary function dump.
- For multisite assembly, registration, analytical normalisation, segmentation review, or mosaic quality control, request kind="{ImageAnalysisWorkflowAuthoringContext.require_kind()}" before finalising the pipeline. That context owns the image-analysis operating rules; this pipeline context owns declaration syntax and compilation.
- Pipeline composition is registry- and contract-driven, not limited to named recipes or presets. Any registered callable, including one registered through the reviewed custom-function route, can participate when its reflected CallableContract is compatible with the step's array shape, ProcessingContract, memory type, runtime-bound parameters, and artifact flow. Compose compatible preprocessing as ordered FunctionSteps, or as a regular-callable list chain only when the described contracts permit it, before the analysis callable.
- Search CLAHE, median denoising, background subtraction, and flat-field correction as processing intents, then describe the exact candidates returned by the live registry. These examples do not promise that a particular backend or package is installed. If no exact compatible candidate is returned, request the custom_function context and register a reviewed implementation rather than substituting a similar search hit.
- Before choosing among normalization, local background removal, illumination correction, or denoising, search the knowledge base for ``preprocessing method selection validation`` and apply that source-backed guidance to the exact registry candidate. The assay expert still owns expected biology and acceptable measurement changes.
- Treat dependency readiness as live evidence. In particular, do not infer that BaSiCPy is usable from a source module, import path, or documentation match; claim it only when the exact callable is returned by {agent_capabilities.search_functions.name} and its described dependency/contract plus pipeline validation succeed.
- An opinionated analysis callable such as MetaXpress neurite outgrowth can still follow compatible preprocessing steps. The CellProfiler-derived workflow remains the more explicit module-by-module reference when comparing equivalent preprocessing and analysis stages; generated CellProfiler lowering normally keeps one module contract per FunctionStep.
- Create one typed draft with {agent_capabilities.create_pipeline.name}; add ordinary single-function steps through {agent_capabilities.add_function_step.name}. Function references come from the registry, and reflected request/config schemas own accepted values. The incremental add-step request does not express a list chain or group-keyed dictionary; for those patterns use one reviewed complete PipelineDocument/code document, or start from the exact importer-generated OpenHCS source and revise it.
- FunctionStep.func may be one callable, a callable-plus-kwargs pair, a chain, or a group-keyed dictionary. Answer the five dataflow questions in the execution model separately. Put variable_components, group_by, and input_source inside processing_config; they are not direct FunctionStep fields. Treat callable-owned artifact contracts as constraints to inspect, not fields to re-declare on the step.
- Reflect the relevant nested config path before editing. A lazy raw None usually means inherit; do not copy fields from examples or flatten pipeline, step, source, materialization, and streaming scopes.
- Validate with {agent_capabilities.validate_pipeline.name}, then render reviewed Python with {agent_capabilities.render_pipeline_source.name}. PipelineDocument source requires the ordered pipeline_steps list and may omit pipeline_config only to select PipelineConfig(); never send config through a parallel side channel.
- Before execution, inspect the compiled artifact and materialization plans. Callable declarations own semantic image, label, measurement, relationship, table, grid, and external-resource contracts; filenames and tuple positions do not. Confirm separately which runtime values are only available during execution and which outputs have persistent targets."""


class ImageAnalysisWorkflowSection(
    StaticAuthoringContextSection,
    ImageAnalysisWorkflowContext,
):
    """Image-analysis operating rules with the complete typed QA policy."""

    section_id = "image_analysis_workflow"
    content = f"""=== IMAGE-ANALYSIS WORKFLOW ===
- For examples/declarations use kind="{PipelineAuthoringContext.require_kind()}"; for missing operations use kind="{CustomFunctionAuthoringContext.require_kind()}". Verify the same reflected signature and defaults in detail/code/form/MCP; an unregistered callable is not an OpenHCS pipeline result. No dispatch on function-name strings or parallel catalogues.
- Keep assembly/grouping distinct: `variable_components=[SITE]` plus `group_by=CHANNEL` compiles one SITE stack per channel. Only with its live percentile-fitting contract, `stack_percentile_normalize` computes one low/high percentile pair over every site; it must not fit a separate percentile pair per field. Inspect the exact callable, not its name.
- Treat registration as a separate branch: calculate one position set, restart with `input_source=PIPELINE_START`, reuse that same position set by consuming its artifact for raw channel stacks or stacks whose analytical normalisation was explicitly fitted across all sites. Never recalculate positions by channel/result.
- Inspect raw mosaics under several percentile windows including full range; keep placement coordinates, crop, scale, and result overlays identical and record each pair/bounds. Compare channel histograms, clipped fractions and segmentation coverage across interiors, joins, quadrants, and complete fields; record per-region object or traced-signal density.
- Display normalisation changes presentation only; compiled analytical FunctionSteps retain parameters, source/group identity, assembled SITE axis, shared positions and artifact provenance.
- Check representative dim structures, bright structures, background, saturation and strong unassigned residuals. Masks: supported/unsupported foreground, missed-signal components, false-negative residual coverage, unsupported-mask coverage, splits/merges and reference-boundary agreement. Traces: intensity along each path/background band, discontinuities, gaps, endpoints, branches, crossings and ownership continuity. Colour/nonzero masks are not support.
- {image_analysis_qa_repair_guidance()}
- Freeze a blinded, spatially distributed representative set across dim/bright, sparse/dense, joins and controls. Tune only on the declared development subset; perturb one parameter with sources/coordinates/preprocessing/display fixed. Report sensitivity of counts, coverage, length, branches, endpoints and control ordering against the claim, not absolute invariance. Score held-out fields once after freezing.
- Record failure, one explicit hypothesis, one semantic change, pipeline identity, compile result, time/peak memory and same-coordinate evidence; multiple simultaneous changes make repair quality unscoreable. Retain rejected attempts.
- Do not preprocess scientific inputs in an external script, use X11/desktop automation, or manipulate viewers behind the MCP surface.
- Apply the targeted claim-scope section below, not blanket rejection for any miss. Recheck identical coordinates after repair. Ask the domain expert if unresolved identity changes the claim.
- Reconcile ROI/measurement identities and reproducible counts/coordinates; completion, aggregate plausibility and layer existence are not scientific acceptance."""


class OpenHCSCustomFunctionRulesSection(ArrayPipeCustomFunctionRulesSection):
    __replaces_registered__ = ArrayPipeCustomFunctionRulesSection

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        return (
            super().render(service)
            + "\n- Declare measurements as MeasurementsArtifactType and return ColumnarRows; declare segmentation as ObjectLabelsArtifactType and return the complete integer label array.\n- Declare path topology as SpatialGraphArtifactType and return one SpatialGraph; use SWCOptions and SpatialGraphROIOptions as projections of that same value rather than independent graph and ROI computations."
        )


class OpenHCSFirstUseOrientationSection(ArrayPipeFirstUseOrientationSection):
    __replaces_registered__ = ArrayPipeFirstUseOrientationSection

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        return (
            super().render(service)
            + '\n- When continuing an analysis, read and reuse its existing pipeline and configuration. Adapt only the required source/layout choices, preserve earlier outputs in a separate destination, and record unavailable acquisitions as missing rather than zero measurements. Validate a representative bounded run before expanding.\n- Continue routine bounded work within existing task authorisation; follow "Task authorization" in openhcs_architecture_quick_start when an action is outside it. Show the target/change, refresh actual state and revision/request tokens, validate, and compile before execution. Capability and confirmation policies still apply.'
        )


class FolderOnboardingStepsSection(
    StaticAuthoringContextSection,
    FolderOnboardingContext,
):
    section_id = "folder_onboarding_steps"
    content = f"""=== FOLDER ONBOARDING WORKFLOW ===
- This is the headless/read-only data route. If the user expects the work to appear in the desktop, stop and request kind="ui_visible_workflow"; its PlateManager state and code document remain the owner throughout onboarding.
- OpenHCS turns microscope files and metadata into a typed source model and storage-independent virtual workspace. Inspecting a path is decoder evidence only: it does not add a UI plate, choose persistent configuration, or author a pipeline.
- Keep the authoritative HCS/Bio-Formats handler for a valid native layout or rich CZI/OME container. Parser recognition alone is insufficient when that format owner requires a complete metadata detection contract; intentionally loose ordinary files may instead use SourceBindingsSource with explicit component identities. SourceBindingsConfig may name/select planes emitted by a recognized handler only when that handler declares projection support.
- Inspect with {agent_capabilities.inspect_dataset_path.name}, query a bounded representative inventory with {agent_capabilities.query_dataset_files.name}, and sample a small region with {agent_capabilities.sample_dataset_image.name}. Never infer dimensions from names or load a full rich container merely to identify it.
- Confirm wells, sites, channels, Z planes, timepoints, source diagnostics, and selected resolution provenance before authoring. If one container has multiple ambiguous datasets or samples, resolve the typed inspection error rather than guessing an index.
- Search/read the example corpus and architecture topics before inventing source bindings. Match the folder to existing examples when possible.
- Once the source model is proven, request kind="pipeline" for typed authoring and kind="headless_execution" for compile/run. Validate compiled source bindings and artifact plans before full execution, then query bounded outputs and request kind="viewer_review" when visual evidence matters."""


class DomainExpertAssistedSetupSection(
    StaticAuthoringContextSection,
    DomainExpertAssistedSetupContext,
):
    section_id = "domain_expert_assisted_setup"
    content = """=== DOMAIN-EXPERT ASSISTED SETUP ===
- Translate biology requests into pipeline intent, but keep the operational burden on the agent: inspect the folder, infer axes, use examples, draft the workflow, compile, run a bounded validation, and show reviewable evidence.
- Treat missing channel names, site layout, Z/time semantics, and expected outputs as validation targets. Ask the expert only for domain choices that cannot be inferred from files, metadata, or examples.
- Choose visible versus headless ownership first. Request kind="ui_visible_workflow" when the expert should see or continue editing the setup; otherwise request kind="folder_onboarding" to inspect data read-only before authoring.
- Keep source binding and config changes reviewable in Python/ObjectState so the expert can reproduce the setup without relying on chat history. Do not claim completion until compiled artifacts, bounded result samples, and viewer or measurement evidence match the requested biological outcome."""


class UiVisibleWorkflowStepsSection(
    StaticAuthoringContextSection,
    UiVisibleWorkflowContext,
):
    section_id = "ui_visible_workflow_steps"
    content = f"""=== UI-VISIBLE WORKFLOW ===
- ObjectState is the UI state authority; code documents are live typed pycodified projections over UI-reflected objects with revision tokens, not standalone scripts.
- This route takes precedence over headless folder onboarding whenever the user asks to open, inspect, or continue work in the desktop. Plate inspection remains diagnostic evidence and must not become a parallel UI setup path.
- Discover or verify the UI bridge with {agent_capabilities.ui_list_bridges.name} and {agent_capabilities.ui_bridge_status.name}; when multiple bridges exist, pin the descriptor/connection rather than guessing.
- Read {UiLiveOverviewStateSurfaceIdentityDeclaration.require_value()} first for the current ObjectState token, revision, snapshot, windows, statuses, and operations contributed by registered UI providers.
- Read the PlateManager state surface with {agent_capabilities.ui_list_state_surfaces.name} and {agent_capabilities.ui_get_state_surface.name}; the selected/source/output rows are the UI authority for visible workflows.
- The declared {ShowLiveResults.operation_id!r} action relates the Plate Manager state to its widget-owned quantitative-results surface through `related_state_surface_ids`. Follow that declared relation after a quantitative run, then read the returned surface_id for bounded table rows, full row counts, artifact location, object/source identity, execution/axis provenance, and truncation flags. Do not select a surface by title matching. This is retained result data, not a mirror of dialog tabs or table cells.
- Read, validate, and apply the PlateManager code document with {agent_capabilities.ui_list_code_documents.name}, {agent_capabilities.ui_get_code_document.name}, {agent_capabilities.ui_validate_code_document.name}, and {agent_capabilities.ui_apply_code_document.name}.
- Add the containing plate directory and initialize with auto-detection. Recognized HCS layouts and CZI/OME stores keep their detected handler; use SourceBindingsConfig only for semantic selection/naming after discovery, or as the SourceBindingsSource ingestion declaration for an otherwise unrecognized arbitrary-file folder.
- For a write within existing task authorisation: read, explain, re-read, validate, then apply using the fresh document revision and declared confirmation policy; retain the mutation receipt and snapshot facts. Follow "Task authorization" in openhcs_architecture_quick_start for actions outside that authority.
- Use kind="{PipelineAuthoringContext.require_kind()}" when revising functions or configuration, then return to this UI-owned route. Bound the pipeline's execution well filter for the first run; a viewer-only filter does not reduce processing. Dispatch init, compile, and run through {agent_capabilities.ui_selected_dataset_workflow.name} with the current selection revision token, and follow the receipt/workflow distinction above.
- After terminal execution, request kind="{ViewerReviewAuthoringContext.require_kind()}" for native-resolution source/result and ROI checks before accepting the analysis; successful execution alone does not establish scientific accuracy.
- For an assay with measurement outputs, completion includes reading the live-measurement surface and reconciling its object identifiers and row cardinality with final labels/ROIs. Invoke the declared Plate Manager Results action when the user should see the same retained tables; do not scrape the widget tree to reconstruct them.
- Retrieve the targeted code/UI knowledge document below only if the ownership boundary remains unclear."""


class OpenHCSDebuggingWorkflowSection(ArrayPipeDebuggingWorkflowSection):
    __replaces_registered__ = ArrayPipeDebuggingWorkflowSection

    @classmethod
    def render(cls, service: AgentAuthoringContextService) -> str:
        results_action_id = ShowLiveResults.operation_id
        return (
            super().render(service)
            + f"""
- Pin one current evidence scope before comparing results: execution_id, debug_session_id when paused, runtime/viewer connection, step/group/invocation identity, and current route keys. Compare the resolved/compiled source-binding order and zero-based callable stack positions with the physical component values on those routes; never merge persistent layers or artifacts from another submission.
- Before changing biological thresholds or algorithm parameters, inspect bounded raw evidence in order. Sample the exact source and routed image planes with {agent_capabilities.sample_dataset_image.name} and {agent_capabilities.sample_viewer_window_image.name}; compare dtype, shape, reported intensity statistics, bounded pixels, and nonzero/saturation behavior for the same field and coordinates. Explicitly request `include_array_values=true` for pixel values, then inspect typed label arrays and ROI payloads with {agent_capabilities.get_viewer_window_payloads.name} and {agent_capabilities.summarize_viewer_window_rois.name}.
- Inspect schema-bearing per-object measurement rows next, not only summaries: verify row/object cardinality, object or label identifiers, source/image identity, units, representative bounded rows, and distributions or outliers against the typed label/ROI payloads.
- For a completed UI-owned execution, list actions and follow the {results_action_id!r} action's `related_state_surface_ids` to the quantitative-results surface; never guess from a title substring. Read it with {agent_capabilities.ui_get_state_surface.name}."""
        )


class ViewerReviewStepsSection(StaticAuthoringContextSection, ViewerReviewContext):
    section_id = "viewer_review_steps"
    content = f"""=== VIEWER REVIEW WORKFLOW ===
- Start from the user's scientific question and define what the final view must let them conclude. Intermediate source, mask, segmentation, and skeleton layers are diagnostic evidence; they do not replace a final result layer that communicates the biological output.
- Review one current execution in raw-evidence order: confirm execution and route identity plus resolved source order; inspect bounded source/output arrays and statistics; inspect typed label IDs and ROI payloads; reconcile schema-bearing per-object measurement rows with those objects; only then interpret the visualization with the biologist. {ImageQaEvidenceRule.ROUTE_LOCAL_VIEWER_IDENTITY.value.capitalize()}. {ImageQaEvidenceRule.REJECT_INVALID_CAPTURE.value.capitalize()}.
- For multisite assembly, registration, analytical normalisation, percentile-window QC, tile-boundary review, and image-result provenance, request kind="{ImageAnalysisWorkflowAuthoringContext.require_kind()}". That context is the canonical operating guide; apply it before interpreting viewer presentation.
- Apply the targeted claim-scope knowledge section below to scientific acceptance and reference disagreement; retain diagnostic errors and uncertainty without substituting perfect accuracy for the requested useful scope.
- Viewer state, payload summaries, ROI counts, bounds, nonzero counts, and layer existence are structural evidence only. They cannot establish pixel-level segmentation or tracing completeness. Before making a completeness claim, retrieve exact native-resolution source and result values: call {agent_capabilities.sample_viewer_window_image.name} with `include_array_values=true` and an adequate `max_array_elements`, scanning tiles when necessary; or call {agent_capabilities.get_viewer_window_payloads.name} with explicit array slices and array values. Request exact shape payloads for ROI results and compare or rasterize them in the same spatial coordinates as the source signal.
- Do not wait for the user to find a missed region by zooming. For segmentation or tracing, compare the final mask/ROI coverage against the relevant raw channel across the claimed field, rank strong unassigned residual components, and inspect representative residual tiles. Report the evidence threshold and uncertain signal; do not silently equate every nonzero source pixel with a true object.
- When measurements are a primary biological result, follow the declared {ShowLiveResults.operation_id!r} action's `related_state_surface_ids` and read the quantitative-results surface, then invoke that Plate Manager Results action so the user can inspect the retained table. The surface supplies bounded raw rows and provenance; the table is the human view of the same data. Do not select by title substring or substitute screenshots or widget-tree cell scraping for either one.
- When the result is a relationship, the final streamed artifact must encode that relationship directly. For example, a neuron-assignment result should give each cell body and its assigned neurites the same stable object or label identity; the viewer may derive matching display colors from that identity. Separate body-label and global-skeleton layers leave the assignment ambiguous and are not a complete user-facing visualization.
- For neurite or other path topology, inspect the final SpatialGraph path Shapes layer rather than only its skeleton mask. Select that layer so the default feature table shows edge identity, shared neuron label, branch distances, tortuosity, and distance from the soma; selecting a row must select the exact authoritative path. SWC is the persistent morphology projection and reopens as physical 3D sample/parent layers through the OpenHCS Napari reader or Fiji SNT; `.graph.roi.zip` is the feature-rich 2D viewer projection of the same graph because standard SWC cannot retain arbitrary edge measurements.
- Keep that final interpretation reproducible: produce it as a callable-owned typed image, label, or graph artifact and stream or materialize it through its compiled plan. Do not fabricate scientific relationships with viewer-only annotations. Inspect both useful intermediate layers and the final result, and treat the review as incomplete when the user cannot visually verify the requested conclusion.
- Three mechanisms are independent. A step's napari_streaming_config or fiji_streaming_config displays eligible outputs during execution; step_materialization_config persists that step's ordinary main-flow result; typed artifact materialization persists named images, labels, measurements, relationships, tables, grids, spatial graphs, or external resources according to the compiled artifact plan.
- `materialize_runtime_artifacts` enables a persistent target; it does not override an artifact output's own materialization declaration. Inspect the compiled artifact plan before promising files: an automatically streamed object-label ROI projection can be streaming-only. When durable label arrays are required, use a declared catalogue projection or an explicit typed artifact materialization that participates in persistence, then verify the reported paths exist before freezing the pipeline.
- To view one specific step, keep pipeline/global viewer enablement disabled and set enabled=true only on that FunctionStep's chosen viewer config. Put a one-well constraint such as B03 in `pipeline_config.partition_filter_config` when the goal is a fast diagnostic run: that bounds loading and execution, and the step viewer cannot emit wells that never entered the compiled domain. Leave the viewer's own partition_filter inherited unless it must narrow that domain further. Use persistent=true when the detached viewer must remain after completion; display, batching, transport, and port choices also inherit unless explicitly overridden.
- If the viewer is the only desired image destination, set `pipeline_config.path_planning_config.partition_filter=0` to keep the automatic final main-flow output runtime-only. This does not disable an explicitly enabled step checkpoint or named-artifact materialization; those have separate owning configs and compiled plans.
- Reflect current fields with {agent_capabilities.describe_config_schema.name} using config_type="step" and path_prefix="napari_streaming_config", "fiji_streaming_config", or "step_materialization_config"; do not copy a historical field list. Recompile after changing a viewer or materialization declaration.
- Stream existing plate images or result artifacts independently with {agent_capabilities.stream_dataset_files_to_viewer.name} or {agent_capabilities.ui_stream_selected_dataset_files_to_viewer.name} when rerunning a step is unnecessary.
- Probe or inspect the viewer with {agent_capabilities.probe_viewer_window.name}, {agent_capabilities.get_viewer_window_state.name}, and {agent_capabilities.get_viewer_window_payloads.name}.
- Treat layer visibility, selection, navigation, zoom, and screenshots as user-controlled presentation state. A user may change them while an agent works. Establish produced content from raw route payloads, label identities, ROI summaries, and bounded array samples; use screenshots only to assess rendering and ergonomics, never to infer that hidden data is absent or to override raw artifact identity.
- Offer compact opinionated analysis and a modular CellProfiler-derived pipeline as distinct workflow choices when both fit the task. Shared operations, successful compilation, synthetic tests, layer counts, or an earlier run do not establish output equivalence or result validation. Claim either only from its own accepted evidence, and claim equivalence only after accepted same-field executions reconcile source order, raw arrays, typed labels/ROIs, and per-object measurements for both workflows.
- Validate and sample payloads with {agent_capabilities.validate_viewer_window_state.name}, {agent_capabilities.sample_viewer_window_image.name}, and {agent_capabilities.summarize_viewer_window_rois.name}; use ROI summaries and nonzero payload checks as concrete transport evidence, then use exact raw-versus-result pixels or rasterized shapes for scientific QA. Layer existence and nonzero pixels prove transport, not scientific adequacy: also verify that the final layer encodes the requested objects, measurements, or relationships across the claimed field."""
