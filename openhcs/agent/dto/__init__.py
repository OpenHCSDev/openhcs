"""DTO exports for OpenHCS microscopy agent contracts.

Generic pipeline/runtime/viewer/dataset DTOs live in ``arraypipe.agent.dto.*``.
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
        "openhcs.agent.dto.plate_synthetic_dto": (
            "SyntheticPlateGenerationRequest",
            "SyntheticPlateGenerationResult",
        ),
    },
)
