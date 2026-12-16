"""OpenHCS microscopy specializations of ArrayPipe authoring contexts."""

from __future__ import annotations

from dataclasses import replace

from arraypipe.agent.authoring_context_declarations import (
    AuthoringContextDeclaration,
    AuthoringContextRoute,
)
from arraypipe.agent.authoring_contexts import (
    CustomFunctionAuthoringContext as ArrayPipeCustomFunctionAuthoringContext,
    DebuggingAuthoringContext as ArrayPipeDebuggingAuthoringContext,
    FirstUseAuthoringContext as ArrayPipeFirstUseAuthoringContext,
    HeadlessExecutionAuthoringContext as ArrayPipeHeadlessExecutionAuthoringContext,
    ObjectStateEditingAuthoringContext as ArrayPipeObjectStateEditingAuthoringContext,
    PipelineAuthoringContext as ArrayPipePipelineAuthoringContext,
    PipelineSystemModelContext,
    SourceBindingWorkflowContext,
    UiVisibleWorkflowAuthoringContext as ArrayPipeUiVisibleWorkflowAuthoringContext,
)
from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget

from openhcs.agent.image_analysis_qa import IMAGE_ANALYSIS_QA_CLAIM_SCOPE_TARGET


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
