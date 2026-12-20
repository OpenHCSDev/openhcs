Concurrency model
=================

ArrayPipe compiles the selected execution axes before starting workers.
OpenHCS supplies the microscopy axis family and processing declarations.
A ``CompiledExecutionBundle`` keeps rich ``runtime_contexts`` separate from
normalized ``transport_contexts`` derived at construction, plus pipeline steps,
assignments, and environment decisions. Pooled submission normalizes the steps;
``for_transport_serialization`` prepares them for a serialized bundle slice.
Bundle construction alone does not serialize or validate every retained object.
Frozen ``CompiledContext`` fields do not make every referenced service or plan
deeply immutable; later runtime plan replacement does not update the transport
snapshot.

Execution units
---------------

The active ``AxisFamily``'s declared ``PartitionAxis`` (``Microscopy.Well`` for
microscopy) normally yields one context per well. Source discovery determines
the available axis values; compiler stages create the corresponding typed step
plans. A worker lane receives its assigned contexts; process transport uses
the normalized snapshots, while fork inheritance can retain the richer runtime
contexts. Compiler-session mutation stays in the parent.

Each immutable ``CompiledContext`` owns its multiprocessing ``axis_id``. Mapping
keys distinguish runtime contexts, including sequential combinations, but do
not encode an axis contract. Bundle projections and worker-lane grouping read
the context-owned identity instead of parsing those keys.

ArrayPipe's ``bundle_execution`` owns the dataset-level execution lifecycle.
``WorkerExecutorResources`` and its subclasses own executor selection,
submission, results, and cleanup; ``worker_lane_execution`` executes a lane.
``worker_lanes`` provides assignment identities and the fork-inherited
process-local bundle authority.

At execution, ``CompiledContext.executing()`` produces an ``ExecutingContext``
that binds its ``WorkerLaneExecutionContext`` directly.
The lane identity references the execution's worker-assignment mapping, without
carrying other workers' processing contexts. Progress projects the current
lane's owned axes; streaming projects the complete assigned axis domain so that
every worker declares the same viewer coordinates. ``ProcessingContext`` does
not retain separate copies of the lane's execution, dataset, worker, or ownership
fields.

Start-method policy
-------------------

``resolve_worker_start_context`` is the single policy for ``spawn``, ``fork``,
and ``forkserver`` selection. It considers the requested method, platform,
server mode, and whether compiled plans require a GPU. The normal compiled-plan
factory leaves ``allow_unsafe_fork`` false: GPU and macOS fork-style requests
resolve to ``spawn``. A direct resolver call can supply the explicit unsafe
override; this is not a normal configuration switch. Windows rejects non-spawn
requests, while Linux CPU execution honors the requested method.

Progress and cancellation
-------------------------

Workers emit typed progress events to the execution's queue. The parent and ZMQ
runtime project those events for UI consumers. ZMQRuntime owns the terminal
execution status and applies cancellation only to the requested execution.
ArrayPipe owns an execution-scoped cancellation authority. Inline and threaded
lanes check it between contexts, steps, and axes: an active callable reaches the
next cooperative boundary before stopping. Process execution terminates owned
workers and can interrupt an active callable without running its Python
finalizers. Cancellation must remain terminal when late worker completion or an
exception reaches the server. Parent-owned teardown remains required even when
a terminated worker cannot run its own callable or context finalizers.
Worker ``AxisCompletedProgressPhase`` (``axis_completed``) events close only
the axis-scoped portion. Terminal dataset/plate steps, post-execute hooks
(including output consolidation), viewer settlement, and final state projection
remain parent-owned; :doc:`progress_runtime_projection_system` defines the
separate final ``SuccessProgressPhase`` (``success``) boundary.

Invariants
----------

These are requirements for execution routes and their callers.
``BundleExecutionRequest`` accepts a caller-supplied progress queue; it does not
validate the origin of every externally supplied multiprocessing primitive.

- compile all selected axes before executing any of them;
- create every multiprocessing primitive from the same resolved context;
- pass typed bundles and values, not reconstructed path dictionaries;
- keep compilation mutation in the parent and mutable execution state in its
  owning runtime context;
- make success, failure, cancellation, and broken-pool paths converge on cleanup.

See :doc:`pipeline_compilation_system`,
:doc:`progress_runtime_projection_system`, and
:doc:`orchestrator_cleanup_guarantees`.
