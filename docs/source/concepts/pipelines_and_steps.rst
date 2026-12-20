Pipelines and steps
===================

A function-step pipeline pairs an ordered ``list[FunctionStep]`` with a
``PipelineConfig``. The declarations say what should happen; compilation
decides the exact work for sources, execution axes, artifacts, memory, and
workers.

FunctionStep
------------

``FunctionStep`` accepts a function pattern and step-level configuration:

.. code-block:: python

   from arraypipe.config.pipeline_config import LazyProcessingConfig, ProcessingConfig
   from arraypipe.array_steps.function_step import FunctionStep
   from openhcs.domains.microscopy.axes import Microscopy

   def normalize(image, *, low=1.0, high=99.0):
       return image

   processing = ProcessingConfig(
       variable_components=[Microscopy.Site],
   )
   normalize_step = FunctionStep(
       func=(normalize, {"low": 1.0, "high": 99.0}),
       name="normalize",
       processing_config=LazyProcessingConfig.from_config(processing),
   )
   pipeline_steps = [normalize_step]

Processing and materialization fields are not direct ``FunctionStep`` keyword
arguments. They belong in the corresponding nested configuration object.

Function patterns
-----------------

The ``func`` field accepts:

- a callable;
- ``(callable, kwargs)``;
- a list containing either form, executed as a chain;
- a dictionary mapping compiled group keys to a callable, ``(callable, kwargs)``,
  or a chain.

Callable contracts—not examples or UI labels—are the authority for accepted
parameters, runtime-injected parameters, required axes, processing behavior,
memory types, and artifacts.

Data flow
---------

By default the first step uses pipeline-start input; later steps consume the
previous step's main-flow result. Processing configuration can select
pipeline-start input, and source-binding configuration can supply named semantic
inputs. Artifact contracts can additionally consume typed results from prior
producers.

The compiled artifact graph records the main-input dependency and the
source-binding plan for consumed callable inputs. Artifact identity is distinct
from the stored location.

PipelineConfig
--------------

``PipelineConfig`` carries pipeline defaults and source declarations. Lazy
step-level configurations inherit through ObjectState from the pipeline and
global scopes. CellProfiler import returns a populated ``PipelineConfig`` plus
the ordered steps it lowered.

Compile before execution
------------------------

``PipelineOrchestrator.compile_pipelines(pipeline_steps)`` resolves saved pipeline
declarations before compiling the selected execution axes. The returned
``CompiledExecutionBundle`` carries rich runtime contexts, separate worker
transport snapshots and assignments, and resolved environment decisions.
The GUI's ordinary Run batch waits for all selected datasets' compile jobs to
complete before submitting execution jobs.

Related pages
-------------

- :doc:`function_patterns`
- :doc:`data_dimensions`
- :doc:`../architecture/processing_semantics`
- :doc:`../architecture/pipeline_compilation_system`
