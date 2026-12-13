"""DTO exports for OpenHCS microscopy agent contracts.

Generic pipeline/runtime/viewer DTOs live in ``arraypipe.agent.dto.*``.
"""

from python_introspect import lazy_exports

__all__ = lazy_exports(
    globals(),
    {
        "openhcs.agent.services.function_catalog_contract_summary": (
            "CellProfilerArtifactBindingSummary",
            "CellProfilerFunctionRuntimeContractSummary",
            "CellProfilerModuleDeclarationSummary",
        ),
        "openhcs.agent.dto.plate": (
            "PlateFileQueryRecordSummary",
            "PlateFileQueryRequest",
            "PlateFileQueryResult",
            "PlateFileStreamRequest",
            "PlateFileStreamResult",
            "PlateImageSampleRequest",
            "PlateImageSampleResult",
            "PlatePathInspectionRequest",
            "PlatePathInspectionResult",
            "SelectedPlateFileQueryTarget",
        ),
        "openhcs.agent.dto.plate_inspection_summary_dto": (
            "PlateInspectionBounds",
            "PlateInspectionComponentSummary",
            "PlateInspectionComponentValue",
            "PlateInspectionConfidence",
            "PlateInspectionHandlerCandidate",
            "PlateInspectionImageFileSummary",
            "PlateInspectionImageRecordSummary",
            "PlateInspectionIngestionRoute",
            "PlateInspectionIssueCode",
            "PlateInspectionParseFailure",
            "PlateInspectionParseSummary",
            "PlateInspectionResultFileRecordSummary",
            "PlateInspectionResultFileSummary",
            "PlateInspectionStatus",
            "PlateInspectionSourceBindingRole",
            "PlateInspectionValueSource",
            "PlateInspectionWorkflowAdvice",
            "PlateInspectionWorkflowScope",
            "PlateInspectionWorkspacePreparation",
            "PlateWorkspacePreparationOperation",
        ),
        "openhcs.agent.dto.plate_selected_dto": (
            "SelectedPlateFileQueryRequest",
            "SelectedPlateFileQueryResult",
            "SelectedPlateFileStreamRequest",
            "SelectedPlateFileStreamResult",
            "SelectedPlateImageInspectionRequest",
            "SelectedPlateImageInspectionResult",
            "SelectedPlateImageSampleRequest",
            "SelectedPlateImageSampleResult",
        ),
        "openhcs.agent.dto.plate_synthetic_dto": (
            "SyntheticPlateGenerationRequest",
            "SyntheticPlateGenerationResult",
        ),
    },
)
