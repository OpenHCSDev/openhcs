System overview
===============

OpenHCS separates declarations, compilation, and execution so that mutable UI
state and backend-specific configuration do not leak into workers.

End-to-end flow
---------------

.. code-block:: text

   user declarations or .cppipe
             |
             v
   PipelineConfig + list[FunctionStep]
             |
             | ObjectState resolves once
             v
   ResolvedPipelineDefinition
     + step_scope_ids / step_provenance
     + admitted artifact graphs
             |
             | one CompilationSession per execution axis
             v
   typed CompiledStepPlan objects
     + per-step source/artifact/execution facts
             |
             v
   CompiledExecutionBundle
     + worker assignments
     + compiled runtime environment
             |
             v
   workers -> RuntimeValueStore -> materialization/export

Declaration boundary
--------------------

``PipelineConfig`` owns pipeline-level configuration, including source-binding
and processing defaults. Each ``FunctionStep`` owns a function pattern and
step-level configuration. Function patterns may be a callable, callable with
keyword arguments, a callable chain, or a dictionary pattern.

The public pipeline is intentionally an ordered linear step list. ObjectState
inheritance lets forms and generated code retain defaults without expanding
every field into a local override. Compilation resolves those effective values
and derives the source and artifact dependency graph internally; that graph is
inspectable execution evidence, not a second user-authored workflow.

The GUI, generated Python, MCP/UI bridge, and CellProfiler importer all converge
on these declarations. There is no second runtime-pipeline object that carries
hidden semantics.

Resolution boundary
-------------------

ObjectState owns generic lazy configuration and live editing. Before compilation
continues, OpenHCS materializes one resolved step object for every enabled
declaration into ``ResolvedPipelineDefinition``, alongside each step's
ObjectState scope identity (``step_scope_ids``), provenance
(``step_provenance``), and admitted artifact graphs. Downstream compiler stages
read semantics from those resolved steps and their callable/module declarations;
they do not repeatedly ask ObjectState to reinterpret fields.

Compilation boundary
--------------------

``CompilationSession`` ties together one ``CompilingContext``, the
``ResolvedPipelineDefinition``, orchestrator, resolved global configuration,
source-workspace projection, optional path resolver, and mutable typed
plans for one execution axis. Its invariants prevent phases from silently
mixing steps, scopes, or contexts.

Each ``CompiledStepPlan`` is the source of truth for the compiled step. It has
typed fields for source bindings, source universe, artifact inputs and outputs,
execution group scope, function pattern, memory conversions, materialization,
backends, and streaming. Compiler stages mutate these fields
instead of maintaining parallel string-keyed dictionaries.

Execution boundary
------------------

``CompiledExecutionBundle`` carries the in-process runtime contexts, their
transport-safe projection, worker assignments, and the compiled runtime
environment. The environment includes multiprocessing start method, threading
choice, and configured worker count. These execution-wide facts belong to the
bundle. ArrayBridge ``ArrayLibrary`` declarations separately project framework
import requirements into fresh child environments; OpenHCS launchers consume
that projection without maintaining framework-specific path rules. Framework-local
device bindings belong to each ``CompiledStepPlan`` because they are derived
from that step's callable contracts. Workers execute the bundle without
resolving declaration configuration again.

Runtime data is represented by nominal value families and stored under typed
artifact keys. ``RuntimeValueStore`` is the authority for validated values,
locations, replacement, queries, and observation history. Projection strategies
adapt values to declared slice or grouping scopes without guessing from raw
array shape.

Owners and adapters
-------------------

OpenHCS owns microscopy wiring: microscope handlers and axes, CellProfiler
module semantics, microscopy processing functions, ROI options, and viewer
adapters. ArrayPipe owns the reusable pipeline application kernel: declarations,
compiler plans, processing contracts, artifacts, runtime values, sessions,
Qt pipeline workflows, and agent services. The remaining extracted packages
own their generic mechanisms:

- ObjectState: lazy configuration and edit/snapshot machinery
- ArrayBridge: memory types, callable memory-role metadata, conversion, child
  import environments, and framework-local device/execution mechanics
- PolyStore: storage, formats, ROI, and virtual-workspace primitives
- metaclass-registry: generic nominal registration and logging-safe discovery
- formbridge: toolkit-neutral reactive forms, preview formatting, services, and
  UI bridge contracts
- pyqt-reactive: PySide6 reactive forms, widgets, managers, and window
  infrastructure over formbridge
- python-introspect: callable/signature analysis and declaration projection
- ZMQRuntime: generic process and transport protocols
- pycodify: Python-source serialization

See :doc:`external_foundations` for the exact documentation boundary.

Related pages
-------------

- :doc:`nominal_ownership`
- :doc:`source_model`
- :doc:`artifact_contract_system`
- :doc:`pipeline_compilation_system`
- :doc:`runtime_value_system`
- :doc:`cellprofiler_interop`
