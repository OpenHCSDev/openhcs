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

   import numpy as np

   from arraybridge.types import MemoryType
   from arraypipe.config.pipeline_config import LazyProcessingConfig, ProcessingConfig
   from arraypipe.array_steps.function_step import FunctionStep
   from arraypipe.memory.decorators import memory_types
   from openhcs.domains.microscopy.axes import Microscopy

   @memory_types(MemoryType.NUMPY, MemoryType.NUMPY)
   def normalize(image: np.ndarray, *, scale: float = 1.0) -> np.ndarray:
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

The decorator declares the callable's input and output memory types;
compilation requires both. An ordinary undecorated function does not acquire
that declaration merely by being wrapped in a ``FunctionStep``.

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

The following is an application-scoped call shape, not standalone startup.
It assumes an initialized OpenHCS microscopy application and global
configuration, existing source files, and valid ``pipeline_config`` and
``pipeline_steps`` values, for example from the import above.

.. code-block:: python

   from pathlib import Path

   from arraypipe.array_pipeline.compiled_execution import CompiledExecutionBundle
   from arraypipe.orchestrator.orchestrator import PipelineOrchestrator

   plate_path = Path("/data/plate").resolve()
   orchestrator = PipelineOrchestrator(
       plate_path,
       pipeline_config=pipeline_config,
   ).initialize()
   resolved_config = orchestrator.get_effective_config()

   execution_bundle: CompiledExecutionBundle = orchestrator.compile_pipelines(
       pipeline_steps,
       resolved_config=resolved_config,
   )

For in-process execution, use the following instead of the compile-only call:

.. code-block:: python

   results = orchestrator.run_in_process(
       pipeline_steps,
       resolved_config=resolved_config,
   )

``run_in_process`` creates and registers a ``LoggedProgressQueue``, compiles the
steps, and passes the orchestrator's progress context to execution. The
lower-level ``execute_compiled_bundle`` boundary accepts an already compiled
bundle together with its progress queue and context. Callers choosing that
boundary must supply those objects; these examples do not implement GUI
scheduling, cancellation controls, or result presentation.

Primary public types
--------------------

The configuration classes follow application field declarations. Inspect exact
fields through the declaration-generated :doc:`../reference/configuration`
rather than copying a static field table. Current import locations for the
main integration surface are:

``arraypipe.array_steps.function_step.FunctionStep``
   A declarative processing step.

``arraypipe.config.pipeline_config.PipelineConfig``
   Pipeline-wide source, execution, and materialization configuration.

``arraypipe.config.pipeline_config.GlobalPipelineConfig``
   Global defaults within the active ObjectState context.

``arraypipe.config.pipeline_config.ProcessingConfig``
   Per-step axis and grouping semantics.

``arraypipe.orchestrator.orchestrator.PipelineOrchestrator``
   The application-facing compile and execute coordinator.

``arraypipe.array_pipeline.compiled_execution.CompiledExecutionBundle``
   The typed product passed from compilation to execution.

``openhcs.interop.cellprofiler.pipeline_import.import_cellprofiler_pipeline``
   The supported CellProfiler ``.cppipe`` import boundary.

Architecture references
-----------------------

- :doc:`../concepts/core_model`
- :doc:`../concepts/pipelines_and_steps`
- :doc:`../architecture/quick_start`
- :doc:`../architecture/index`
