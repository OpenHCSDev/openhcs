Execution cleanup guarantees
============================

ArrayPipe's compiled execution boundary owns cleanup across success, failure,
cancellation, and a broken process pool. OpenHCS uses that boundary
for microscopy plates; viewer adapters and domain post-execution hooks remain
on their application declarations.

Viewer acquisition is part of that execution transaction. If one required
viewer fails to launch or readiness validation fails after earlier viewers were
acquired, bootstrap rolls back those acquisitions in reverse order. It releases
an external viewer client without terminating the external endpoint, while an
OpenHCS-owned viewer process and endpoint are stopped and released.

Parent responsibilities
-----------------------

The parent shuts down the executor, closes the exact execution cancellation
scope, releases progress resources, and applies viewer persistence policy. For
thread-backed execution, the parent waits for every lane to join before it
resets shared in-memory storage and cleans the merged compiled framework/device
footprint. It does not terminate persistent viewers that remain healthy by
configuration.

Worker responsibilities
-----------------------

On normal Python unwinding, an inline or process-isolated worker attempts to
release its process-local backend and exact ArrayBridge framework/device
footprint, then clear its runtime store after each context. This includes caught
callable failures and cancellation detected at a cooperative boundary.
Thread-backed lanes defer backend reset and framework allocator cleanup to the
parent boundary because sibling lanes share the same process. Their
context-local runtime stores are still cleared after observations are retained.
Worker failures are returned as typed execution results when possible; pool
failure still enters the parent cleanup path.

That unwinding also attempts to clear the context-local image-stack reuse
cache, including in thread-backed lanes. The cache is independent of shared
allocator cleanup. Observations already received by the parent remain available
for parent-owned plate steps and analysis consolidation.

Process workers install default ``SIGTERM`` handling. Process-mode cancellation
can terminate an active callable without running its context or worker
``finally`` blocks. Parent-owned teardown must not rely on those blocks having
run, and cannot recover observations a terminated worker never returned.

Ordering
--------

1. record terminal cancellation at the generic execution lifecycle when requested;
2. stop submitting work and interrupt only the targeted execution;
3. collect or cancel outstanding futures; inline and thread-backed cancellation
   cooperates at callable boundaries, while process cancellation can interrupt
   an active callable;
4. shut down the executor using the execution's multiprocessing context;
5. clean runtime and framework resources at the owning process boundary;
6. reconcile viewer lifecycle and progress state;
7. surface the execution outcome, or propagate a teardown failure.

During Python unwinding, backend reset and framework cleanup are independent
``ExitStack`` callbacks; both are attempted, but their errors can propagate,
including as an ``ExceptionGroup``. A failure there can prevent the following runtime-store
clear and replace an earlier returned axis outcome. Cleanup therefore does not
promise to preserve the primary failure. The parent's nested ``finally`` blocks
still attempt viewer shutdown, progress release, and cancellation-scope finish.
Direct callers must provide the required progress context so resource ownership
is explicit.

See :doc:`concurrency_model` and
:doc:`streaming_boundary_and_wrappers`.
