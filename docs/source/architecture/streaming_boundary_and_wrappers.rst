Streaming boundary and viewer integration
=========================================

OpenHCS treats viewer streaming as an integration surface. It owns microscopy
semantics and application policy, but it does not duplicate generic storage or
transport machinery.

Ownership
---------

``zmqruntime``
  Owns ZMQ endpoints, control/data request contracts, ping/pong readiness,
  acknowledgments, generic viewer process registration, and lifecycle state.

``polystore``
  Owns streaming backends and the reusable wire-payload builders for source,
  producer, display, and component metadata.

``arraypipe``
  Owns the viewer declaration family, streaming compilation into step plans,
  compiled producer identities, managed viewer lifecycle, and detached launch
  policy.

``openhcs``
  Owns microscopy viewer declarations and source semantics, plus the Napari/Fiji
  adapters that project received batches into native application state.

See :doc:`external_foundations` for the extracted-package boundary. This page
documents the OpenHCS integration and cross-package invariants; it does not
reproduce the internal class architecture of either dependency.

Compiled streaming path
-----------------------

Viewer streaming is a compiled output path, not a directory scan performed by
the viewer.

1. A concrete ``StreamingConfig`` declaration owns the viewer identity,
   endpoint, display policy, and visualizer factory. The compiler iterates the
   root registry and records enabled instances on ``CompiledStepPlan``.
2. Function execution contextualizes each returned value according to its exact
   compiled artifact plan. Main-flow images are recorded in the execution-local
   ``StepOutputManifestStore``; non-main-flow artifacts remain typed runtime
   values selected by their compiled artifact edges.
3. Output finalization streams actual main-flow records from that manifest.
   Artifact outputs use their ``ArtifactMaterializationTargetPlan`` instead.
   A stream-only target can therefore publish an object-label artifact without
   inventing a persistent file or pretending that it is an image output.
4. ``StreamComponentMessageExtraAuthority`` combines the configured viewer
   surface with producer identity, source metadata, and display-axis semantics.
   PolyStore serializes and dispatches that request through its registered
   streaming backend.
5. The OpenHCS viewer adapter receives the typed payload, while generic ZMQ
   request/reply and acknowledgment behavior remains in ZMQRuntime. Napari then
   routes by declared producer and component domains and applies layer updates on
   the Qt thread.

This path has two independent identities:

producer identity
  Identifies the compiled step and exact output surface that emitted the value.
  ``CompiledStepPlan`` derives ``StreamProducerIdentity`` directly from the
  compiled plan and the returned-output or artifact context
  (``producer_identity_for_main_flow()`` and ``producer_identity_for_artifact()``).

source identity
  Identifies the source image plane or source domain represented by the value.
  It comes from runtime payload provenance and compiled source relations.

One must not be reconstructed from the other. A produced image can retain a
source plane while having a new producer, and multiple output occurrences can
share a display name without sharing producer identity. The output manifest is
lineage for values produced by this execution; stale files that merely match an
output directory pattern are not candidates.

At the receiver boundary, PolyStore's window projection uses
``StreamProducerIdentity.projection_key`` as part of the declared route identity.
Item-aligned producer identities and component projection modes determine the
receiver route. Window grouping rejects distinct producers at the same declared
component coordinate and data type. ArrayPipe contributes the compiled
producer/source/component facts using the application's source declarations.
Neither layer recreates the projection key with filenames, titles, or local
tuple conventions.

Object labels and image context
-------------------------------

Object-label values remain object-label artifacts through recording,
materialization, and viewer dispatch. The artifact-type materialization strategy
owns their automatic ROI/shape representation. Core streaming code does not
branch on a CellProfiler module name or infer labels from an ndarray dtype.

When a callable deliberately renders an image from labels, the compiled
``source_context_source`` relation selects the label artifact as the output's
context source. Runtime contextualization then uses
``ObjectLabelValue.contextualize_image_output()``. Whole-image spatial semantics
retain their declared context. Otherwise the invocation's plane-output
projection owns the transformation: a full runtime-plane projection requires
matching source-plane provenance and rendered shape, including for a depth-one
axis, while an invocation without that projection does not fabricate one. Array
rank alone never creates source identity.

See :doc:`runtime_value_system` for the general output-context and projection
rules and :doc:`artifact_contract_system` for compiled artifact relations.

Viewer startup and readiness
----------------------------

ArrayPipe's ``ManagedViewerLifecycleMixin`` is the reusable viewer lifecycle
boundary; ZMQRuntime's ``ViewerStateManager`` remains the process-wide instance
registry.
Each viewer is one ``ViewerFamily`` class (``NapariViewer``, ``FijiViewer``)
declaring its wire name, backend, display settings and lifecycle class;
configuration keys, compiled output keys and titles derive from it. The
streaming-config registry is keyed by these classes, and ``ViewerType`` is the
boundary enum derived from the registry for wire and form fields.

A stream's display config carries its own axis declarations
(``DeclaredAxis``: name, label, roles, value kind). A viewer lays the stream
out from those declarations and its own ``ViewerSlotFamily`` (napari: stack or
layer; Fiji: C, Z, T or a window), never from the axis family active in the
viewer process, so it shows any domain's axes. Control messages go through one
``ViewerControlAction`` family: every viewer inherits the lifecycle actions,
unknown messages answer ERROR, and pong capabilities derive from the registry.
An existing endpoint is reusable only after a typed control reply proves that a
compatible viewer is ready. Endpoint files or bound ports are discovery facts,
not readiness evidence.

Execution bootstrap records each acquired viewer as it is returned. A later
launch or readiness failure rolls back only those recorded acquisitions:
processes owned by that lifecycle are stopped, while a connected external
endpoint keeps running and only the transient client is released. This prevents a partial
multi-viewer startup from leaking processes without turning external discovery
into process ownership.

Napari owns its widgets and layer mutation on the Qt main thread. Its detached
entry point constructs the viewer, enters the Qt event loop, and uses an initial
Qt callback to install the recurring message timer before binding the ZMQ
endpoints. Thus an advertised endpoint can service control traffic; socket
publication cannot race ahead of a live event loop. ZMQRuntime then proves
readiness with the strict PING/PONG contract described in the
`ZMQRuntime viewer-streaming documentation
<https://github.com/OpenHCSDev/ZMQRuntime/blob/main/docs/source/architecture/viewer_streaming_architecture.rst>`_.

Detached Qt environment policy belongs to ArrayPipe's viewer launch boundary.
The ``ViewerProcessPlatform`` declaration selects the platform behavior before
its child starts. On Linux it selects XCB when the caller has not selected another
Qt platform, disables X11 shared-memory transport for the detached process, and
disables Mesa's blocking vertical-blank wait. The latter is a liveness
constraint: a renderer blocked on vblank can starve the same Qt loop that must
answer readiness and data messages. These settings belong to the detached
viewer launch policy, not to global application initialization or a benchmark
workaround.

Settlement and transient viewer evidence
----------------------------------------

Transport acceptance is not proof that a deferred Qt layer update succeeded.
The incoming ``NapariImagePayload`` declaration requires component metadata
before the receiver copies data or queues a batch. Missing coordinates produce
an error reply on the data socket rather than a successful acknowledgement.
Napari records an exception from a scheduled route update against that exact
route while keeping the event loop alive. Accepted work that fails before a
route can be resolved remains attached to the intake cycle until settlement
reports it. A later accepted batch cannot erase that failure. A new intake cycle
after terminal settlement can recover; route-specific failures remain until a
successful update or explicit route/viewer-state clearing.
The ``settle`` control action starts
or observes an incremental drain of the remaining debounced updates. Each
control reply carries a typed ``ViewerSettleProgress`` record with a phase,
completed and total update counts, and the currently active route. Napari
schedules bounded native work on the Qt thread. Control transport owns its
socket independently, keeping settlement observable during a native layer
mutation. Replies also report work-unit progress and whether a native work unit
is active.

The caller polls that progress until it reaches ``complete`` or ``failed``. Its
timeout is a **no-progress deadline**, not a cap on total settlement time:
advancing the completed route or work-unit count renews the deadline. A declared
active native mutation is not treated as an idle viewer. A large legitimate transfer
can therefore take longer than the configured interval while still failing a
viewer that is genuinely stalled. Fiji uses the same wire contract and reports
terminal progress for its synchronous update path. Every recorded route must
succeed before settlement completes, so an exception crosses the asynchronous
Qt boundary instead of becoming a silent log message or an unrelated timeout.

Compiled plate execution follows this order on success:

1. settle every execution viewer;
2. read typed state from non-persistent viewers while their endpoints are live;
3. attach the state evidence to the execution result;
4. stop non-persistent viewers and release their owned endpoints.

Functional streaming tests can consequently assert actual image and label/shape
layers, route identity, component domains, and nonzero payload summaries even
when the viewer is intentionally closed at the end of the run. Persistent
viewers remain governed by their configured lifecycle policy during ordinary
pipeline runs.

Every non-persistent viewer launched through ArrayPipe's managed lifecycle is
registered in ZMQRuntime's exact ``EndpointProcessGroup`` owner. Execution-server
teardown stops every process held by that owner, including viewers left behind
by an interrupted execution. A persistent viewer remains detached for reuse after that execution
session ends and is stopped through its typed viewer-control endpoint or the
manager that retains its exact process handle. Neither lifecycle rediscovers
children from ports, process names, or command lines.
Each retained endpoint process also owns one terminal observation that reaps
the child when it exits, even if no later caller polls the process handle.

Bounded viewer control projection
---------------------------------

Viewer inspection distinguishes caller controls from runtime projection policy.
``ViewerPayloadControlOptions`` owns the route, axis selection, array bounds,
and per-record shape bound declared by the caller.
``ViewerPayloadProjectionOptions`` composes those controls with transfer policy
that is internal to the requested operation. The ROI-summary route selects the
``SUMMARY`` member of ``ViewerShapePayloadProjection`` and one global shape
budget. Napari therefore converts and transports only shape type and metadata
for at most that many ROI members across the complete response; it does not
serialise geometry merely to discard it in the agent service. Raw payload
inspection retains the full projection when explicitly requested.

Layer isolation is one typed control operation rather than a client-side
sequence of state and navigation requests. ``ViewerLayerIsolationControlOptions``
owns route normalisation, effective visibility, selection, and selected-route
navigation. Napari resolves every requested route and preflights every
navigation before mutating a layer. It then applies the prepared projection in
one Qt turn, refreshes the overlay once, and returns the resulting state. A
missing route or invalid axis therefore cannot leave a partially isolated
viewer, and command latency does not grow by one control round trip per layer.

Failure boundaries
------------------

- Compilation fails when a streaming declaration or required source metadata is
  invalid.
- Output contextualization fails when a declared source relation, plane axis,
  provenance count, or value shape is inconsistent.
- Readiness fails unless the control endpoint returns the typed PONG required by
  policy within one deadline.
- Stream settlement fails on any deferred layer-route exception.
- Stream settlement also fails when the typed completed-update count makes no
  forward progress for the configured deadline; total elapsed settlement time
  is not itself a failure.
- Non-persistent execution fails cleanup if its viewer remains active; runtime
  acceptance also verifies that its owned endpoint was released.
- Layer isolation fails before mutation when any requested route or selected
  route navigation is invalid.

Do not repair these boundaries with port-existence readiness, copied viewer-name
tables, filename-derived producer identity, shape-based source inference,
transport threads that mutate Qt state, or retries that hide a blocked event
loop.
