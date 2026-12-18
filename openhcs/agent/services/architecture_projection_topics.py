"""Concrete architecture topic projections for the agent inspection service."""

from __future__ import annotations

from arraypipe.config import pipeline_config
from arraypipe.dataset_sources.source_bindings_config import (
    SourceBindingsConfig,
    StepSourceBindingsConfig,
)
from arraypipe.source.source_binding_workspace import SourceBindingWorkspaceProjector
from arraypipe.dataset_sources.source_metadata_filters import MetadataExtractionRule
from arraypipe.array_steps.function_step import FunctionStep

from arraypipe.agent.services.architecture_projection_service import (
    ArchitectureTopicProjection,
    InternalApiSymbolSpec,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline
from openhcs.interop.cellprofiler.plate_workspace import (
    CellProfilerPlateWorkspacePreparer,
    prepare_cellprofiler_input_workspace,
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
    application_translation_notes_text = (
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
                pipeline_config.PipelineConfig.__name__,
                "Ordinary public pipeline configuration returned by translation.",
                pipeline_config.PipelineConfig,
                pipeline_config.GlobalPipelineConfig,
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
