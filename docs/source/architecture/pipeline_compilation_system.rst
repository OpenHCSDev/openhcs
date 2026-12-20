Pipeline compilation
====================

OpenHCS uses ArrayPipe to compile all selected execution axes before running
any of them. ``arraypipe.array_pipeline`` owns compilation and typed plans;
``arraypipe.orchestrator`` owns coordination and execution resources. OpenHCS
supplies microscopy declarations and application adapters. The compiler is
organized around resolved declarations, sessions, and typed plan fields—not a
public promise of a fixed number of phases.

Inputs and outputs
------------------

Input
  ``PipelineConfig`` plus ``list[FunctionStep]`` and an initialized
  ``PipelineOrchestrator``.

Output
  A ``CompiledExecutionBundle`` owning runtime and transport contexts, worker
  assignments, and the compiled runtime environment.

Resolve once
------------

The normal compiler path resolves the submitted pipeline and each step from
saved ObjectState declarations once via ``ObjectState.resolve_saved_object()``
without registering editor states. ``ResolvedPipelineDefinition`` groups the
enabled resolved steps, their ``step_scope_ids`` map (stable step index to
ObjectState scope identity), and their ``step_provenance`` map (saved-field
provenance), and admits fixed invocation contracts and artifact graphs once
before axis fanout.

All step semantics remain on those resolved steps and their authoritative
callable or module declarations. Later stages must not call ObjectState again to
recover ``group_by``, source bindings, or other semantic fields.

Callable catalog and preparation boundary
-----------------------------------------

Pipeline-source parsing and code/transport normalization are not compilation.
``FunctionStepTransportAuthority`` normalizes callable identity for those
boundaries. When the callable's registry owner is already loaded,
``RegisteredCallableLookup.registered_callable()`` projects that owner directly;
it does not prepare the full catalogue or import execution-only runtimes.
Cold normalization and later catalog discovery must return the same registered
wrapper identity rather than create a second callable projection.

Native module families may declare both their owned callable names and the
catalogue module that exposes them. Catalogue discovery projects those nominal
claims, rejects duplicate canonical names, and does not maintain a parallel
module-to-function list.

Compilation owns the deferred warmup. Authoring and validation lower patterns
through ``normalize_function_pattern()``, which prepares nothing. When
``ResolvedPipelineDefinition`` initializes for compilation,
``normalize_prepared_function_pattern()`` runs
``CallablePreparation.from_callable(...).prepared_callable()`` for every enabled
callable (executing declaration-owned module or callable preparation hooks)
before contracts are read and lowered into typed ``FunctionReference`` and
``CallableContract`` values. A first compilation may therefore pay catalog and
backend preparation costs; function-step orchestration does not own another
preparation phase in its hot path. A spawn worker may still resolve a reference
and rebuild a process-local callable cache because parent-process caches cannot
cross that process boundary.

This ordering is an ownership boundary, not merely a startup optimization.
Source inspection must stay safe and bounded, while compilation must fail if a
selected callable cannot be resolved or prepared. Do not move catalog-wide
discovery into source loading, defer preparation until the first image batch,
or maintain a second source-only callable registry.

Compilation sessions
--------------------

ObjectState resolves the saved pipeline scope and its inherited defaults into
one concrete ``GlobalPipelineConfig`` snapshot. Worker assignment, the runtime
environment and ``AxisCompilationRequest`` consume that same snapshot; none
reconstructs a separate lazy configuration to read effective values.

``AxisCompilationRequest`` carries this resolved configuration into axis
fanout. For each axis, ``AxisCompilationRequest.context_for()`` constructs a
mutable ``CompilingContext`` (the compilation phase of ``ProcessingContext``)
and projects the pipeline's source-image-set identity policy, resolved step axis
filters, and bound ``PostExecuteHook`` instances onto it before constructing the
narrower session boundary. Once axis compilation finishes,
``CompilingContext.freeze()`` produces a ``CompiledContext`` whose fields cannot
be reassigned; execution creates an ``ExecutingContext`` from it. The bundle
retains rich runtime contexts and separately derives pickle-safe transport
contexts at construction. Replacing a
runtime plan later does not update those transport snapshots.
``CompilationSession`` does not retain a second pipeline-configuration owner.

Each axis receives a ``CompilationSession`` joining:

- the axis ``CompilingContext``
- the shared ``ResolvedPipelineDefinition`` (resolved steps, scope IDs,
  provenance, and admitted artifact graphs)
- global and orchestrator configuration
- the virtual source-workspace projection
- the mutable ``CompiledStepPlan`` map
- path-resolution, dataset-scope, metadata-writer, and transport execution facts

A compiler stage accepts the session or a narrower typed request derived from
it; it does not pass loosely related dictionaries between phases.

Typed step plans
----------------

``CompiledStepPlan`` is deliberately mutable during compilation and becomes the
single plan authority for a step. Important fields include:

- input/output paths and storage backends
- source binding, source universe, and source load plans
- main-flow dependency
- artifact input/output plans and execution group scope
- compiled function pattern and callable contracts
- variable components, grouping, and sequential filters
- input, output, and execution memory roles plus framework-local device bindings
- materialization plans and enabled streaming declarations

Stages mutate these fields directly. Code should not recreate
``context.step_plans[index]["special_outputs"]``-style semantic dictionaries.
Callable execution scope remains on the compiled invocation contract. Worker
assignments and runtime-environment decisions remain on
``CompiledExecutionBundle``.

Planning order and invariants
-----------------------------

The implementation may split or combine internal stages, but these dependencies
remain stable:

1. declaration configuration is resolved before plan semantics are consumed;
2. source workspace and source universes exist before source-bound inputs are
   validated;
3. callable/module contracts exist before the artifact graph and paths are
   finalized;
4. artifact satisfaction is decided before runtime input edges are required;
5. memory, runtime projection, materialization, worker start, and
   framework-device facts are validated before the execution bundle is emitted.

Compile completeness and runtime ownership
------------------------------------------

Before a function step can execute, its plan requires an axis identity, input
and output paths, variable components, read/write backends, pipeline position,
compiled function pattern, and other execution-owned fields. Failure is reported
as a compilation error rather than repaired with runtime fallback logic.

Values that only a producer can create are different from compile-time facts.
They become ``RuntimeValue`` instances during execution and fail as typed
``RuntimeValueStore`` resolution errors if a required producer did not publish
them. Viewer process readiness, render progress, settlement, evidence capture,
and cleanup are runtime service/protocol responsibilities. They are not fields
on ``CompiledStepPlan``.

Execution bundle
----------------

``CompiledExecutionBundle`` includes ``CompiledRuntimeEnvironmentPlan``. That
plan records the selected multiprocessing start method and its reason, threading
mode, server mode, GPU enablement facts, and configured worker count. The bundle
also owns the axis-to-worker assignments and projects its axis identities from
the compiled ``ProcessingContext`` values. Runtime-context mapping keys identify
individual contexts and must not be parsed as a second axis authority.
Framework-local device bindings remain on the compiled step plans that derived
them. Workers consume these compiled decisions instead of resolving global
configuration again.

Execution scopes
----------------

Callable contracts declare either ``AXIS`` or ``PLATE`` execution scope.
Ordinary image, segmentation, and measurement steps are axis-scoped: workers
execute them for each compiled plate axis and record typed observations.

A plate-scoped step is terminal. Workers skip it during axis execution. After
the successful axis phase, the parent runtime merges exact observations from
its execution contexts and constructs the declared ``RuntimeArtifactBatch``
inputs. The default ``DatasetStepSchedule`` visits each terminal step once;
a specialized schedule can repeat steps, and completion reuse can avoid an
actual callable invocation. Spreadsheet and CPA database exports use this
parent-owned route to consume records across the compiled axes rather than
one worker-local axis. A plate-scoped step in a non-terminal position, missing
required merged inputs, or with ambiguous artifact scope is a compile/runtime
error rather than a fallback to per-axis execution.

At the receiving execution boundary, the parent publishes recorded saved-output
observations to each metadata target; partial saved outputs are retained when
execution fails. On success, this publication precedes viewer settlement. While
an image value is still typed, materialization records its semantic source
projection beside the complete storage address. The address
identifies the stored file; the projection preserves collapsed axes and source
contributors without reconstructing either from its filename. Step plans
declare the output targets, and the final plate refresh merges and deduplicates
their persisted projections across axes without creating a second metadata
owner.

Adding compiler behavior
------------------------

1. Identify the authoritative declaration that owns the new fact.
2. Add a typed field or typed nested plan to ``CompiledStepPlan`` or the runtime
   environment as appropriate.
3. Populate it in a stage with explicit prerequisites.
4. Validate it at the earliest complete boundary and require it at runtime.
5. Test session identity, missing prerequisites, serialization, and worker use.

Do not add a parallel context dictionary, hardcoded backend-name switch, or
fallback lookup chain.

Related pages
-------------

- :doc:`system_overview`
- :doc:`source_model`
- :doc:`artifact_contract_system`
- :doc:`runtime_value_system`
- :doc:`streaming_boundary_and_wrappers`
