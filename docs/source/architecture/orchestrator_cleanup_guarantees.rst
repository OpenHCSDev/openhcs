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

An inline or process-isolated worker releases its process-local backend and
exact ArrayBridge framework/device footprint, then clears its runtime store
after each context, including when cancellation or callable failure is reached.
Thread-backed lanes defer backend reset and framework allocator cleanup to the
parent boundary because sibling lanes share the same process. Their
context-local runtime stores are still cleared after observations are retained.
Worker failures are returned as typed execution results when possible; pool
failure still enters the parent cleanup path.

Every completed or failed axis also clears its context-local image-stack reuse
cache, including in thread-backed lanes. That cache is independent of shared
allocator cleanup. Typed runtime observations remain available for parent-owned
plate steps and analysis consolidation.

Ordering
--------

1. record terminal cancellation at the generic execution lifecycle when requested;
2. stop submitting work and interrupt only the targeted execution;
3. collect or cancel outstanding futures and let an active callable reach a safe boundary;
4. shut down the executor using the execution's multiprocessing context;
5. clean runtime and framework resources at the owning process boundary;
6. reconcile viewer lifecycle and progress state;
7. surface the execution outcome, or propagate a teardown failure.

Backend reset and framework cleanup are independent ``ExitStack`` callbacks;
both are attempted, but their errors can propagate, including as an
``ExceptionGroup``. A failure there can prevent the following runtime-store
clear and replace an earlier returned axis outcome. Cleanup therefore does not
promise to preserve the primary failure. The parent's nested ``finally`` blocks
still attempt viewer shutdown, progress release, and cancellation-scope finish.
Direct callers must provide the required progress context so resource ownership
is explicit.

See :doc:`concurrency_model` and
:doc:`streaming_boundary_and_wrappers`.
