"""Concrete architecture topic projections for the agent inspection service."""

from __future__ import annotations

from openhcs.agent.services.architecture_projection_service import (
    ArchitectureTopicProjection,
    InternalApiSymbolSpec,
)
from openhcs.core.callable.function_step_transport import FunctionStepTransportAuthority
from openhcs.core.config.pipeline_config import (
    GlobalPipelineConfig,
    PipelineConfig,
    SourceBindingsConfig,
    StepSourceBindingsConfig,
)
from openhcs.core.orchestrator.orchestrator import PipelineOrchestrator
from openhcs.core.source.source_binding_workspace import SourceBindingWorkspaceProjector
from openhcs.core.source.source_metadata_filters import MetadataExtractionRule
from openhcs.core.steps.function_step import FunctionStep
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline
from openhcs.interop.cellprofiler.plate_workspace import (
    CellProfilerPlateWorkspacePreparer,
    prepare_cellprofiler_input_workspace,
)
from openhcs.runtime.zmq.zmq_execution_client import ZMQExecutionClient
from openhcs.runtime.zmq.zmq_execution_signature import ZMQExecutionRequestPayload
from openhcs.runtime.zmq.zmq_execution_submission import OpenHCSExecutionSubmission
from openhcs.serialization.pycodify_formatters import FunctionStepFormatter


class PipelineModelArchitectureTopic(ArchitectureTopicProjection):
    topic_id = "pipeline_model"
    title = "OpenHCS pipeline model"
    summary = (
        "How OpenHCS represents user work as FunctionStep declarations, lazy "
        "configuration, and rendered reviewable source."
    )
    concepts_text = (
        "FunctionStep is the declaration object agents should reason about; MCP drafts FunctionStepSpec DTOs and only later resolves them into FunctionStep objects.",
        "GlobalPipelineConfig owns session defaults; PipelineConfig represents per-pipeline lazy overrides without materializing inherited defaults.",
        "FunctionStepTransportAuthority normalizes callable identity before serialization, compile, or process-boundary transport.",
        "Rendered Python is a review/export artifact, not the canonical MCP state.",
    )

    def symbol_specs(self) -> tuple[InternalApiSymbolSpec, ...]:
        return (
            InternalApiSymbolSpec(
                "core.FunctionStep",
                FunctionStep.__name__,
                "Pipeline declaration authority for one processing step.",
                FunctionStep,
            ),
            InternalApiSymbolSpec(
                "core.GlobalPipelineConfig",
                GlobalPipelineConfig.__name__,
                "Session-wide default configuration authority.",
                GlobalPipelineConfig,
            ),
            InternalApiSymbolSpec(
                "core.PipelineConfig",
                PipelineConfig.__name__,
                "Per-pipeline lazy override configuration authority.",
                PipelineConfig,
                GlobalPipelineConfig,
            ),
            InternalApiSymbolSpec(
                "core.FunctionStepTransportAuthority",
                FunctionStepTransportAuthority.__name__,
                "Canonical callable normalization before source/process transport.",
                FunctionStepTransportAuthority,
            ),
            InternalApiSymbolSpec(
                "serialization.FunctionStepFormatter",
                FunctionStepFormatter.__name__,
                "Python source rendering authority for FunctionStep declarations.",
                FunctionStepFormatter,
            ),
        )


class CellProfilerTranslationArchitectureTopic(ArchitectureTopicProjection):
    topic_id = "cellprofiler_translation"
    title = "CellProfiler to OpenHCS translation"
    summary = (
        "How .cppipe modules, images, objects, and measurements are parsed and "
        "translated into ordinary public OpenHCS pipeline declarations."
    )
    concepts_text = (
        "CellProfiler .cppipe text is parsed into ordered ModuleBlock records.",
        "CellProfilerModule is the nominal registry whose declarations own module lookup, settings lowering, artifact contracts, callable selection, and processing configuration.",
        "import_cellprofiler_pipeline translates parsed modules into the same FunctionStep and PipelineConfig declarations authored by native OpenHCS pipelines.",
        "The importer derives stack axes, post-stack grouping, previous-step versus pipeline-start main flow, and exact named artifact contracts from source, module, callable, and producer declarations.",
        "The returned public declarations enter the ordinary OpenHCS compile and execution path without a generated-pipeline or retained .cppipe runtime carrier.",
    )
    cellprofiler_translation_notes_text = (
        "A CellProfiler Image name becomes an OpenHCS semantic source binding or runtime image input.",
        "A CellProfiler Object name becomes an OpenHCS object-label runtime value or artifact contract.",
        "A CellProfiler Measure module becomes a backend function whose typed measurement or relationship observations are recorded in RuntimeValueStore independently of file materialization.",
        "CellProfiler SaveImages, ExportToSpreadsheet, and ExportToDatabase are explicit executable FunctionStep declarations; plate-wide table/database exporters use terminal PLATE execution scope.",
        "A .cppipe does not choose native OpenHCS viewer, checkpoint, VFS, or persistence intent that it never declared; inspect the compiled materialization plans separately.",
    )

    def symbol_specs(self) -> tuple[InternalApiSymbolSpec, ...]:
        return (
            InternalApiSymbolSpec(
                "cellprofiler.CPPipeParser",
                CPPipeParser.__name__,
                "Parses CellProfiler .cppipe text into module records.",
                CPPipeParser,
            ),
            InternalApiSymbolSpec(
                "cellprofiler.ModuleBlock",
                ModuleBlock.__name__,
                "Ordered CellProfiler module and setting record consumed by translation.",
                ModuleBlock,
            ),
            InternalApiSymbolSpec(
                "cellprofiler.CellProfilerModule",
                CellProfilerModule.__name__,
                "Nominal declaration registry for CellProfiler module semantics.",
                CellProfilerModule,
            ),
            InternalApiSymbolSpec(
                "cellprofiler.import_cellprofiler_pipeline",
                "import_cellprofiler_pipeline",
                "Pure translation boundary returning public steps and configuration.",
                import_cellprofiler_pipeline,
            ),
            InternalApiSymbolSpec(
                "core.FunctionStep",
                FunctionStep.__name__,
                "Ordinary public processing-step declaration returned by translation.",
                FunctionStep,
            ),
            InternalApiSymbolSpec(
                "core.PipelineConfig",
                PipelineConfig.__name__,
                "Ordinary public pipeline configuration returned by translation.",
                PipelineConfig,
                GlobalPipelineConfig,
            ),
        )


class SourceSemanticsArchitectureTopic(ArchitectureTopicProjection):
    topic_id = "source_semantics"
    title = "Source bindings and semantic image names"
    summary = (
        "How filenames, metadata, source bindings, and virtual workspace names "
        "preserve image/object semantics."
    )
    concepts_text = (
        "CellProfiler setup modules lower directly into the same SourceBindingsConfig used by native OpenHCS pipelines.",
        "Filename-derived axes and semantic aliases must enter through MetadataExtractionRule and StepSourceBindingsConfig rather than ad hoc parsing at call sites.",
        "Prepared CellProfiler workspaces are logical OpenHCS input workspaces, not native microscope folders.",
    )

    def symbol_specs(self) -> tuple[InternalApiSymbolSpec, ...]:

        return (
            InternalApiSymbolSpec(
                "source.MetadataExtractionRule",
                MetadataExtractionRule.__name__,
                "Declarative filename/metadata extraction rule.",
                MetadataExtractionRule,
            ),
            InternalApiSymbolSpec(
                "source.SourceBindingsConfig",
                SourceBindingsConfig.__name__,
                "Pipeline-level source-universe and semantic binding declaration.",
                SourceBindingsConfig,
            ),
            InternalApiSymbolSpec(
                "source.StepSourceBindingsConfig",
                StepSourceBindingsConfig.__name__,
                "First-class FunctionStep field for semantic input bindings.",
                StepSourceBindingsConfig,
            ),
            InternalApiSymbolSpec(
                "source.SourceBindingWorkspaceProjector",
                SourceBindingWorkspaceProjector.__name__,
                "Projects resolved source bindings into an OpenHCS workspace.",
                SourceBindingWorkspaceProjector,
            ),
            InternalApiSymbolSpec(
                "cellprofiler.CellProfilerPlateWorkspacePreparer",
                CellProfilerPlateWorkspacePreparer.__name__,
                "CellProfiler folder-to-workspace preparation authority.",
                CellProfilerPlateWorkspacePreparer,
            ),
            InternalApiSymbolSpec(
                "cellprofiler.prepare_cellprofiler_input_workspace",
                "prepare_cellprofiler_input_workspace",
                "High-level CellProfiler input workspace preparation function.",
                prepare_cellprofiler_input_workspace,
            ),
        )


class ExecutionRuntimeArchitectureTopic(ArchitectureTopicProjection):
    topic_id = "execution_runtime"
    title = "Compile and execution runtime"
    summary = (
        "How authored pipelines become normalized execution submissions without "
        "exposing live orchestrator objects."
    )
    concepts_text = (
        "MCP should create draft refs and submissions, not expose live PipelineOrchestrator methods.",
        "ZMQ execution payloads are the process boundary authority for compile and run requests.",
        "OpenHCSExecutionSubmission is the client-side nominal payload; ZMQExecutionRequestPayload is the server-side normalized request.",
    )

    def symbol_specs(self) -> tuple[InternalApiSymbolSpec, ...]:

        return (
            InternalApiSymbolSpec(
                "core.PipelineOrchestrator",
                PipelineOrchestrator.__name__,
                "Core compile/execution coordinator; exposed to agents only through handles.",
                PipelineOrchestrator,
            ),
            InternalApiSymbolSpec(
                "core.FunctionStepTransportAuthority",
                FunctionStepTransportAuthority.__name__,
                "Normalizes pipeline definitions before execution transport.",
                FunctionStepTransportAuthority,
            ),
            InternalApiSymbolSpec(
                "runtime.OpenHCSExecutionSubmission",
                OpenHCSExecutionSubmission.__name__,
                "Client-side nominal ZMQ execution payload.",
                OpenHCSExecutionSubmission,
            ),
            InternalApiSymbolSpec(
                "runtime.ZMQExecutionRequestPayload",
                ZMQExecutionRequestPayload.__name__,
                "Server-side normalized execution request payload.",
                ZMQExecutionRequestPayload,
            ),
            InternalApiSymbolSpec(
                "runtime.ZMQExecutionClient",
                ZMQExecutionClient.__name__,
                "ZMQ client for compile/run submissions.",
                ZMQExecutionClient,
            ),
        )
