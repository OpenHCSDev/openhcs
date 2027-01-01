"""Registry of benchmark pipelines."""

from __future__ import annotations

from collections.abc import Mapping

from benchmark.contracts.pipeline import PipelineSpec

NUCLEI_SEGMENTATION = PipelineSpec(
    name="nuclei_segmentation",
    description="BBBC021 nuclei segmentation (CellProfiler-equivalent)",
    parameters={"cppipe_reference_index": 0},
)

PIPELINE_REGISTRY: Mapping[str, PipelineSpec] = {
    NUCLEI_SEGMENTATION.name: NUCLEI_SEGMENTATION,
}


def pipeline_specs() -> tuple[PipelineSpec, ...]:
    """Return materialized benchmark pipeline specs."""
    return tuple(PIPELINE_REGISTRY.values())


def get_pipeline_spec(name: str) -> PipelineSpec:
    """Retrieve pipeline specification by name."""
    try:
        return PIPELINE_REGISTRY[name]
    except KeyError as exc:
        raise KeyError(
            f"Unknown pipeline '{name}'. Available: {list(PIPELINE_REGISTRY)}"
        ) from exc
