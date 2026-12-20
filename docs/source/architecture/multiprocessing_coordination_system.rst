Multiprocessing coordination
============================

ArrayPipe coordinates multiprocessing from compiled execution facts.
OpenHCS supplies microscopy declarations rather than a second task-planning
model.

1. The dataset-source model discovers execution-axis values.
2. ``PipelineCompiler`` produces frozen ``CompiledContext`` records for the
   compiled axis values and sequential combinations; referenced plans and
   services retain their own lifecycle.
3. Bundle assembly retains rich runtime contexts and derives normalized
   transport snapshots. Worker-safe step projection happens at pooled
   submission or when preparing a serialized bundle slice, not during that
   initial context capture.
4. The worker-start policy chooses one multiprocessing context for the entire
   execution.
5. The selected ``WorkerExecutorResources`` implementation submits assigned
   worker lanes; each lane executes its ordered contexts and returns typed
   ``ExecutionResult`` values.

Worker-lane planning projects the ``CompiledExecutionBundle`` for the selected
route. Fork workers may inherit rich runtime contexts. Process-pool workers
receive normalized context snapshots and worker-safe steps through the pool;
prepared workers receive a serialized bundle slice. Each executing context
creates its own runtime store and caches. Progress and results cross process boundaries through
their declared channels and messages.
Cancellation remains parent-owned: process workers are interrupted through the
execution server's worker ownership boundary, whereas inline and threaded lanes
observe the execution-scoped cooperative cancellation signal directly.

Generic code must not ask the orchestrator for hard-coded component names.
Component identities come from the source model and nominal component
declarations. See :doc:`component_system_integration` and
:doc:`concurrency_model`.
