from __future__ import annotations

from enum import Enum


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
