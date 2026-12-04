Public API orientation
======================

OpenHCS currently exposes a small declaration boundary and a lower-level
compile/execute boundary. This page intentionally documents those current
surfaces rather than a nonexistent ``Pipeline`` wrapper.

Read :doc:`../architecture/quick_start` first for the shared desktop, Python,
CellProfiler, and MCP route.

Pipeline declarations
---------------------

``FunctionStep`` wraps a callable, tuple-with-keyword-arguments, callable chain,
or dictionary function pattern. Step processing semantics belong in its nested
configuration objects.

.. code-block:: python

   from openhcs.core.config.pipeline_config import LazyProcessingConfig, ProcessingConfig
   from openhcs.core.steps.function_step import FunctionStep
   from openhcs.domains.microscopy.axes import Microscopy

   def normalize(image, *, scale=1.0):
       return image * scale

   processing = ProcessingConfig(
       variable_components=[Microscopy.Site],
   )
   step = FunctionStep(
       func=(normalize, {"scale": 0.5}),
       name="normalize",
       processing_config=LazyProcessingConfig.from_config(processing),
   )
   pipeline_steps = [step]

Do not pass ``variable_components``, ``group_by``, or materialization fields
directly to ``FunctionStep``. They are owned by ``processing_config`` and the
relevant materialization configuration.

CellProfiler import
-------------------

.. code-block:: python

   from openhcs.interop.cellprofiler.pipeline_import import (
       import_cellprofiler_pipeline,
   )

   pipeline_steps, pipeline_config = import_cellprofiler_pipeline(
       "analysis.cppipe",
       source_root="/data/plate",
   )

The result contains ordinary ``FunctionStep`` declarations and a
``PipelineConfig``. There is no generated runtime-pipeline object or semantic
sidecar. Import validates each enabled module before lowering it. Modules that
require interactive desktop input are rejected with an error rather than being
silently omitted from the headless ``FunctionStep`` projection.

Compilation and execution
-------------------------

``PipelineOrchestrator.compile_pipelines`` returns the typed
``CompiledExecutionBundle`` consumed by execution.

.. code-block:: python

   from pathlib import Path

   from objectstate import set_global_config
   from openhcs.core.config.pipeline_config import GlobalPipelineConfig
   from openhcs.core.orchestrator.orchestrator import PipelineOrchestrator
   from openhcs.core.progress.types import ProgressExecutionContext

   plate_path = Path("/data/plate").resolve()
   set_global_config(GlobalPipelineConfig, GlobalPipelineConfig())
   orchestrator = PipelineOrchestrator(
       plate_path,
       pipeline_config=pipeline_config,
   ).initialize()

   execution_bundle = orchestrator.compile_pipelines(pipeline_steps)

   progress_context = ProgressExecutionContext(
       execution_id=f"local::{plate_path}",
       subject_id=str(plate_path),
   )
   progress_queue = (
       execution_bundle.runtime_environment.worker_start
       .multiprocessing_context()
       .Queue()
   )

   results = orchestrator.execute_compiled_bundle(
       execution_bundle=execution_bundle,
       progress_queue=progress_queue,
       progress_context=progress_context,
   )

Applications should normally let the GUI or an execution service own progress
queue lifecycle, cancellation, and result presentation. The explicit call above
documents the current low-level boundary.

Primary public types
--------------------

The configuration classes are synthesized by ObjectState. Inspect exact fields
through the declaration-generated :doc:`../reference/configuration` rather than
copying a static field table. These are the stable import locations for the
main integration surface:

``openhcs.core.steps.function_step.FunctionStep``
   A declarative processing step.

``openhcs.core.config.pipeline_config.PipelineConfig``
   Pipeline-wide source, execution, and materialization configuration.

``openhcs.core.config.pipeline_config.GlobalPipelineConfig``
   Process-wide defaults installed in the ObjectState context.

``openhcs.core.config.pipeline_config.ProcessingConfig``
   Per-step axis and grouping semantics.

``openhcs.core.orchestrator.orchestrator.PipelineOrchestrator``
   The application-facing compile and execute coordinator.

``openhcs.core.execution.compiled_execution.CompiledExecutionBundle``
   The typed product passed from compilation to execution.

``openhcs.interop.cellprofiler.pipeline_import.import_cellprofiler_pipeline``
   The supported CellProfiler ``.cppipe`` import boundary.

Architecture references
-----------------------

- :doc:`../concepts/core_model`
- :doc:`../concepts/pipelines_and_steps`
- :doc:`../architecture/quick_start`
- :doc:`../architecture/index`
