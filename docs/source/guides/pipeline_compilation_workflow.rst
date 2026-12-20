Pipeline compilation workflow
=============================

Compilation lowers typed declarations into runtime plans. The responsibilities
below describe that boundary, not a public phase-number API. Resolved step
fields belong to ``CompiledStepPlan`` rather than a separate dictionary schema.

Inputs
------

``PipelineOrchestrator.compile_pipelines`` requires an initialized orchestrator
and accepts an ordered ``Sequence[AbstractStep]``, copied to a list for
compilation. Together they provide:

- a ``PipelineConfig`` and ObjectState scope topology;
- the microscope/source workspace and selected execution axes;
- callable, module, source, and artifact declarations;
- per-step processing, materialization, filtering, and streaming configuration.

Compiler authorities
--------------------

``CompilationSession`` owns cross-step state for one compiling context. Each
context has a mutable ``CompiledStepPlan`` per resolved step. Sequential
combinations can produce several contexts for the same partition axis; they do
not share one axis-wide plan map. Compiler stages query declaration authorities
and registry strategies to populate these plans.

The main responsibilities are:

1. read the effective global configuration and resolve saved step declarations;
2. lower callable patterns and contracts;
3. resolve source universes, source bindings, and main-flow dependencies;
4. plan artifact satisfaction and materialization;
5. resolve axes, grouping, memory conversion, devices, and runtime adapters;
6. run the configured compile validators and assemble a
   ``CompiledExecutionBundle``.

Execution boundary
------------------

The bundle retains rich in-process compiled contexts separately from its
transport-normalized snapshots, worker assignments, and environment decisions.
Its frozen dataclass does not deep-freeze runtime services or author
configuration objects; replacing a runtime plan does not update an existing
transport snapshot. Callable/contract normalization is not a blanket guarantee
that arbitrary supplied objects are serializable. Execution receives the
compiled plans at this boundary. The GUI and ZMQ execution service both use
compile-before-execute admission.

Debugging
---------

Start with the declaration and the corresponding ``CompiledStepPlan`` field.
Then identify the compiler stage that owns that field and the nominal
declaration it queries. See :doc:`../development/pipeline_debugging_guide` and
:doc:`../architecture/pipeline_compilation_system`.
