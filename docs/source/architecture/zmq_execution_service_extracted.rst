ZMQ execution transition
========================

ZMQRuntime owns generic transport; ArrayPipe owns the compiled-execution
adapter and session lifecycle. ``openhcs.application.OpenHCS`` supplies the
microscopy application's endpoint identity, launcher and runtime imports.
The generic ``EndpointApplication`` declaration owns exact expected-versus-
observed compatibility, and the connection retains the readiness
``PongResponse`` carrying the observed identity. OpenHCS supplies one versioned
application declaration for execution and UI endpoints. The UI observes the
resulting compatibility value and may request a state-preserving endpoint and
desktop restart. No second probe, copied version field, or UI-owned connection
flag participates in the decision.

Each ``EndpointConnectionAttempt`` executes under one cancellation authority,
either allocated by the attempt or supplied by its caller. Cancelling that
authority raises ``EndpointConnectionCancelledError`` and disconnects a
connection that won a late readiness race. The endpoint function-catalogue
service supplies its request cancellation to the connection attempt as well,
so GUI teardown covers endpoint-lock waiting, process startup, readiness, and
catalogue polling without a second flag or timeout. OpenHCS can therefore
accept teardown during endpoint startup without treating it as a server
failure or matching text.

``TransportEndpoint`` also owns the configured data/control port pair and the
exact subset currently occupied. Proof-gated stale cleanup and forced local
release descend through the selected transport declaration as well. Launchers
and test harnesses use that typed endpoint authority instead of duplicating the
control-port offset, reconstructing a pair, or branching on transport mode.
Every transport declaration also projects its endpoint-specific startup-lock
path. ZMQRuntime acquires that lock across processes under the caller's shared
cancellation token and operation deadline, so concurrent desktop and MCP
clients cannot both launch a server for the same endpoint.

ZMQRuntime also owns the execution status transition boundary. Terminal states
are immutable, a cancellation request addresses one execution, and queued
cancellation does not interrupt an unrelated running execution. OpenHCS extends
the generic interruption hook with its exact orchestrator and worker ownership;
inline and threaded work then stops at the next cooperative boundary.

OpenHCS execution submission reuses ZMQRuntime's monotonic
``OperationDeadline`` across endpoint startup, progress registration, task
serialisation, and the execute request. ``OpenHCSZMQConfig`` owns this dedicated
submission budget separately from the shorter budget for status, stop, and
other control requests. Startup activity may refresh the endpoint inactivity
deadline, but it cannot extend the caller's total submit budget. OpenHCS reports
separately whether preparation expired before the execute request or the
request was sent without a reply, so callers do not invent an execution
identifier or retry an unknown outcome blindly. Synchronous request serialization
is checked against the deadline after it returns; the deadline does not preempt
that Python work.

Headless MCP and desktop workflows share one ``Session``
(``arraypipe.session.session``), specialized by ``OpenHCSSession``, rather than
maintaining a separate headless job store. ``Session`` owns one
``ZMQClientService`` for the active connection and records each accepted
ordinary run as a ``SubmittedExecution`` carrying the
dataset scope, prepared ``ZMQExecutionRequestBuilder``, and accepting endpoint
``PongResponse``. ``Session.follow()`` polls that client through
ZMQRuntime's ``ExecutionStatusPoller`` until a terminal status arrives and
records a ``FinishedExecution`` pairing the submitted request, accepting
endpoint handshake, and server ``ExecutionRecord`` (including results and timing
boundaries), without recreating clients or mirroring transport progress in a
separate OpenHCS job registry.

The ordinary ZMQ client checks the endpoint's OpenHCS application compatibility
before sending any compile or execution request. Benchmark callers use that same
admission method; they do not maintain a separate version rule.

Targeted single-execution cancellation remains on
``ZMQExecutionClient.cancel_execution()``, which returns the bounded control
response. An ``OK`` response reports that the lifecycle cancellation transition
was applied; already-terminal and unknown executions return errors. The response
does not carry a separate applied flag or execution-status snapshot. Poll status
when that observation is needed; a client timeout alone does not prove
successful cancellation. Session-level batch stopping uses the ``StopExecution``
operation through ``ExecutionControl.shut_down_execution_server()`` and
ZMQRuntime's ``EndpointShutdownService`` (escalating to a force kill on a second
stop). Optional runtime-observation export follows the same submission path: the
agent path policy validates the destination, and the client/server shared
auxiliary declaration carries it and its typed value-or-outcome scope to the
existing execution server. Outcome-only export does not require runtime array
values to return to the parent when the compiled plan does not need them. It
retains file-export paths from the same compiled output contexts as a full
observation, without collecting intermediate runtime records. The
benchmark layer need not submit a second kind of job to collect that evidence.
Both export scopes carry the producing server execution ID, and the ordinary
export writer will not replace an existing file. The benchmark finaliser
checks that ID against the completed ordinary job before retaining its receipt.
The current value and outcome exports also compare execution-result membership
with the compiled axis set; a successful subset cannot become a completed
measurement merely because its reported axes succeeded.
The server-owned observation also carries a startup snapshot of its Python
interpreter and installed distribution versions. Benchmark receipts project
that observation without treating the client environment as the server's.
The snapshot does not establish the environment of a remote worker.
The ordinary compiled-run result also projects the server's completion summary
and typed output-plate metadata; benchmark adapters consume those projections
instead of decoding transport response keys themselves.

A source-backed dataset may retain an original ``subject_id`` while declaring a
different prepared ``execution_subject_id`` (the prepared execution dataset
root). The shared ``ZMQExecutionIdentity`` selects ``execution_subject_id`` when
present, independently of an optional ``selected_pipeline_path``. The pycodified
pipeline source remains the pipeline authority, and ``AgentPathDatasetAccess``
enforces the agent path policy on dataset roots and outputs before submission.

The execution server owns one ``FunctionCatalogPreparation`` from
``arraypipe.runtime.zmq.function_catalog_server``. On a cold cache,
``RegistryService`` launches the launcher's dedicated
``--prepare-capabilities`` mode as an isolated child so behaviour probing runs
on that interpreter's main thread without recursively constructing another
execution server. The server projects preparation snapshots while clients
poll, and its shutdown cancels the shared ``OperationCancellation``, stops the
exact child if it is still alive, and joins the preparation thread before
backend cleanup. Both the preparation child and a newly spawned execution
server receive the environment projected by ArrayBridge's ``ArrayLibrary``
declarations (``ArrayLibrary.child_environment()``). The same declaration-owned
framework requirements therefore govern parent admission, catalogue preparation,
and server startup; OpenHCS does not rebuild NVIDIA wheel paths in either
launcher.

The execution client starts its server from the OpenHCS data directory rather
than inheriting an arbitrary caller working directory. The shared OpenHCS log
path declaration owns both the server log and its startup journal. A successful
readiness handshake removes the journal; a failed startup retains it beside the
log so the last reported phase remains available for diagnosis.

``RegistryService`` asks each registry's ``is_available_for_catalog()`` before
admission. The base check requires library availability and loading the declared
module inventory; it is not a universal device warm-up guarantee. Runtime
behaviour probing belongs to catalogue preparation. The admitted inventory is
cached and reused on both sides of persistent-cache preparation until the
service is explicitly cleared. Within that cached
inventory, a partially installed optional runtime stays absent instead of being
re-admitted by a later discovery read after its failed import.

For native callables, local nominal declarations own any catalogue-module
projection. Only declarations on that module's public surface enter the
browsable catalogue; an explicitly transported private decorated callable can
still be reconstructed from its own contract. Cache identity includes the
declared source mtimes and framework admission context. Distinct admission
contexts, such as CPU-only and GPU-capable sessions, own distinct persistent
cache documents and therefore cannot replace one another during concurrent
preparation. A failed projection publishes no partial catalogue, and PolyStore's
atomic JSON writer replaces one cache as a complete document. A reader that
encounters an older or invalid document leaves the path intact while fresh
preparation publishes its replacement. Clearing the service releases the
prepared catalogue, metadata, registry inventory, and resolved callable views.
The transport service therefore consumes one declaration-derived catalogue instead of synchronizing a second function
registry.

Catalogue control messages preserve the endpoint's complete membership revision
across full and filtered pages. Detail reads and callable-reference reads require
that revision, and a reference contains the registry-owned canonical key and
processing contract. Desktop and local MCP consumers can therefore resolve one
selected callable without importing every catalogue member or reclassifying its
semantics locally.

Batch shutdown is likewise bound to the exact typed endpoint, including its host
and transport. Cleanup cannot reinterpret a non-default TCP endpoint through a
local transport default.

See :doc:`external_foundations`.
