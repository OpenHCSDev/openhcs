OpenHCS core model
==================

OpenHCS supplies microscopy declarations and application wiring to the ArrayPipe
compiler and runtime. Together they turn source data and analysis declarations
into validated execution plans, then record typed results and materialized
outputs.

The model in one diagram
------------------------

.. code-block:: text

   microscope files, metadata, or remote sources
                     |
                     v
             SourceBindingsConfig
                     |
   PipelineConfig + ordered FunctionStep declarations
                     |
                     | resolve configuration once
                     v
         resolved pipeline + compilation sessions
                     |
                     | validate sources, artifacts,
                     | memory, scope, and workers
                     v
           CompiledExecutionBundle
                     |
                     v
     runtime values -> stores -> exports/viewers

Declarations
------------

A function-step pipeline pairs an ordered ``list[FunctionStep]`` with
``PipelineConfig``. A step contains a function pattern and nested configuration
for processing, sources, materialization, data types, filters, and viewers.
``PipelineDocument`` carries the normalized configuration, steps, and optional
source text.

The GUI, Python code transport, agent/UI bridge, and CellProfiler importer all
produce the same declarations.

Sources
-------

Dataset sources (including registered microscope sources) interpret plate
layouts and metadata. Source bindings give semantic aliases to selected images
and metadata. Compilation records source-binding decisions alongside the
virtual-workspace projection. ``CompiledSourceUniversePlan`` records selector
resolution and binding-origin decisions; it is distinct from the concrete
``SourceFileUniverse`` of filenames and backend used for an execution scope.

Axes and processing
-------------------

Stack assembly does not by itself determine the shape passed to a callable.
Three independent declarations matter:

- ``variable_components`` says what changes along the assembled stack axis;
- ``group_by`` groups assembled arrays and routes dictionary patterns;
- ``ProcessingContract`` contributes per-plane, whole-stack, flexible, or
  volumetric-to-slice behavior. The complete callable contract and invocation
  environment also govern image-payload handling.

Configuration and ObjectState
-----------------------------

Global, pipeline, and step configuration can inherit across context and class
hierarchies. ObjectState owns generic lazy resolution, live editing, provenance,
and snapshots. The compiler materializes resolved steps once; later stages read
the resolved declarations rather than repeatedly resolving individual fields.

Contracts and artifacts
-----------------------

Callable contracts declare memory types, required axes, allowed grouping,
processing contract, execution scope, runtime adapter, and artifact inputs and
outputs. CellProfiler module leaves derive invocation-specific ``ArtifactSpec``
inputs and outputs into that same callable contract. Compiler source plans,
input edges, and invocation output plans represent the resulting dependencies
and runtime selections.

Artifacts are semantic values—not filenames or Python output-slot names. The
artifact graph determines producers and dependencies; typed plans add runtime
addresses and materialization targets.

Compilation
-----------

Each compiled axis or sequential-combination context uses a
``CompilationSession`` tying its ``ResolvedPipelineDefinition`` to the source
projection and mutable ``CompiledStepPlan`` map. Step plans contain source,
artifact, function, memory, framework-device, materialization, and streaming
facts. Compilation assembles the plans, worker assignments, and runtime
environment decisions into a ``CompiledExecutionBundle``.

Runtime values
--------------

Runtime results include images, masks, object labels, measurements,
relationships, sparse labels, grids, tables, and external files.
``RuntimeValueStore`` records them under typed artifact keys and exact execution
scope. Semantic artifact identity is distinct from the location records used
for materialized files.

CellProfiler
------------

A ``.cppipe`` is parsed into module records. Setup modules contribute ordinary
source bindings and executable modules contribute ordinary ``FunctionStep``
declarations. ``CellProfilerModule`` subclasses own settings, callables,
artifacts, processing semantics, and measurements. No generated semantic
sidecar is required to execute or reload the resulting public declarations.

Extracted foundations
---------------------

OpenHCS owns the microscopy application and domain wiring. ArrayPipe owns the
shared processing kernel described above. ObjectState, ArrayBridge, PolyStore,
metaclass-registry, formbridge, pyqt-reactive, python-introspect, ZMQRuntime, and
pycodify own their other reusable mechanisms. OpenHCS documentation describes
integration with those packages rather than duplicating their internal
architecture.

Next reading
------------

- :doc:`pipelines_and_steps`
- :doc:`data_dimensions`
- :doc:`../architecture/system_overview`
- :doc:`../architecture/external_foundations`
