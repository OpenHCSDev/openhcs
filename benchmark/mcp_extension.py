"""Optional OpenHCS MCP declarations supplied by the benchmark package.

Importing this module is the explicit extension-loading boundary. The
declarations register through OpenHCS's existing AutoRegisterMeta owner; the
product package never imports this repository-only package.
"""

from __future__ import annotations

from arraypipe.agent.capabilities import AgentDataclassRequestServiceInvocation
from arraypipe.agent.capability_declarations import AgentCapabilityDeclaration
from arraypipe.agent.capability_transport import ToolName
from arraypipe.agent.capability_exposition import (
    AgentCapabilityExposition,
    CapabilityTargetContext,
    CapabilityVisibility,
    CapabilityWorkflowGroup,
)

from benchmark.contracts.control import (
    BenchmarkCaseCatalog,
    BenchmarkCaseDiscoveryRequest,
    BenchmarkRunInspection,
    BenchmarkRunInspectionRequest,
    BenchmarkRunReport,
    MeasuredPipelineRunFinalizationRequest,
    MeasuredPipelineRunInspection,
    MeasuredPipelineRunInspectionRequest,
    MeasuredPipelineRunReport,
)
from benchmark.contracts.measured_run_receipt import MeasuredPipelineRunReceipt
from benchmark.control_service import BenchmarkControlService
from arraypipe.agent.capability_exposition import CapabilityWorkflowStage


class BenchmarkCapability(AgentCapabilityDeclaration):
    """Expert capability for benchmark control and inspection."""

    service = "benchmark_control"
    data_exposure = ("local_benchmark_paths", "benchmark_result_artifacts")
    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.BENCHMARKING,
        workflow_stage=CapabilityWorkflowStage.INSPECTION,
        target_context=CapabilityTargetContext.BENCHMARK_RUN,
        visibility=CapabilityVisibility.EXPERT,
    )


class MeasuredPipelineCapability(BenchmarkCapability):
    """Shared request boundary for one completed ordinary-pipeline run."""

    input_contract = MeasuredPipelineRunInspectionRequest


class DiscoverBenchmarkCasesCapability(BenchmarkCapability):
    wire_name = ToolName("list_benchmark_cases")
    title = "List benchmark cases"
    description = (
        "Select exact comparison-manifest case names and report source readiness "
        "without acquiring datasets or running a pipeline."
    )
    exposition = BenchmarkCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DISCOVERY,
    )
    input_contract = BenchmarkCaseDiscoveryRequest
    output_contract = BenchmarkCaseCatalog
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(context.path_policy),
        method=lambda service, request: service.discover_cases(request),
    )


class InspectBenchmarkRunCapability(BenchmarkCapability):
    wire_name = ToolName("inspect_benchmark_run")
    title = "Inspect benchmark run"
    description = (
        "Returns the typed recorded rerun invocation and lifecycle status, "
        "append-only observation progress, and discovered structured result "
        "artifacts for one local output directory. Page artifacts with "
        "artifact_offset and artifact_limit until next_artifact_offset is null."
    )
    input_contract = BenchmarkRunInspectionRequest
    output_contract = BenchmarkRunInspection
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(context.path_policy),
        method=lambda service, request: service.inspect_run(request),
    )


class ReportBenchmarkRunCapability(BenchmarkCapability):
    wire_name = ToolName("report_benchmark_run")
    title = "Report benchmark run"
    description = (
        "Render a bounded comparison-suite report from the same typed receipt "
        "and validated observation artifact used for run inspection. Recorded "
        "intervals are not presented as a matched-concurrency speedup."
    )
    input_contract = BenchmarkRunInspectionRequest
    output_contract = BenchmarkRunReport
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(context.path_policy),
        method=lambda service, request: service.report_run(request),
    )


class InspectMeasuredPipelineRunCapability(MeasuredPipelineCapability):
    wire_name = ToolName("inspect_measured_pipeline_run")
    title = "Inspect measured pipeline run"
    description = (
        "Inspect a completed ordinary OpenHCS pipeline measurement from its typed "
        "receipt and bounded source, observation, and job-summary evidence. Output "
        "files are not inspected or integrity-verified by this tool. This does not "
        "submit or poll an execution job; use the normal headless execution tools "
        "for that."
    )
    output_contract = MeasuredPipelineRunInspection
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(context.path_policy),
        method=lambda service, request: service.inspect_measured_run(request),
    )


class FinalizeMeasuredPipelineRunCapability(BenchmarkCapability):
    wire_name = ToolName("finalize_measured_pipeline_run")
    title = "Finalize measured pipeline run"
    description = (
        "Validate the runtime observation and retain a typed benchmark receipt "
        "for an ordinary execution the OpenHCS session already finished "
        "(openhcs_run_datasets with a runtime observation export path). The "
        "submission, server record and endpoint identity come from the session; "
        "this tool does not submit or poll a separate benchmark job."
    )
    mutating = True
    side_effects = ("writes_measured_run_evidence",)
    exposition = BenchmarkCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.CONTROL,
        target_context=CapabilityTargetContext.HEADLESS_SESSION,
    )
    input_contract = MeasuredPipelineRunFinalizationRequest
    output_contract = MeasuredPipelineRunReceipt
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(
            context.path_policy, context.session
        ),
        method=lambda service, request: service.finalize_measured_run(request),
    )


class ReportMeasuredPipelineRunCapability(MeasuredPipelineCapability):
    wire_name = ToolName("report_measured_pipeline_run")
    title = "Report measured pipeline run"
    description = (
        "Render a concise report from the same bounded completed-run receipt "
        "inspection; evidence warnings are retained in the result. The report "
        "does not certify pipeline output files."
    )
    output_contract = MeasuredPipelineRunReport
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: BenchmarkControlService(context.path_policy),
        method=lambda service, request: service.report_measured_run(request),
    )


__all__ = (
    "BenchmarkCapability",
    "MeasuredPipelineCapability",
    "BenchmarkControlService",
    "DiscoverBenchmarkCasesCapability",
    "InspectBenchmarkRunCapability",
    "ReportBenchmarkRunCapability",
    "InspectMeasuredPipelineRunCapability",
    "FinalizeMeasuredPipelineRunCapability",
    "ReportMeasuredPipelineRunCapability",
)
