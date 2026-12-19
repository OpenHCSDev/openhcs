ZMQ Server Browser System
=========================

Overview
--------

OpenHCS uses ArrayPipe's thin wrapper over the generic pyqt-reactive browser:

- Generic base: ``pyqt_reactive.widgets.shared.ZMQServerBrowserWidgetABC``
- ArrayPipe adapter: ``arraypipe.qt.widgets.shared.zmq_server_manager.ZMQServerManagerWidget``

This split keeps UI infrastructure generic while ArrayPipe supplies execution
progress semantics and topology validation. For execution progress, the browser
is a projection consumer and does not own a second subscriber. For endpoint
observation, the generic browser owns one immutable
``EndpointObservationSnapshot``. The OpenHCS main window derives the configured
endpoint's status-bar presentation and Plate Manager's contextual Connect/Compile
action from that snapshot. Client connection
ownership remains with ZMQRuntime's ``EndpointClientSession`` rather than being
inferred from browser rows.

Boundary
--------

This page documents the ArrayPipe browser behavior used by OpenHCS:

- progress topology validation
- execution tree construction and presentation

Generic widget infrastructure (tree rebuild/state sync/poll scheduling and
endpoint actions) remains owned by ``pyqt-reactive``, while toolkit-neutral
endpoint observation snapshots and scan coalescing live in ``formbridge``.
ZMQRuntime owns the typed shutdown modes, execution, and outcomes used by those
actions.

Browser Components
------------------

- ``EndpointObservationSnapshot``:
  canonicalises responsive heartbeats and in-progress startup observations by
  port, then derives endpoint status without persistent connection flags.
- ``RuntimeExecutionTopology``:
  derives worker/partition ownership and step names from each retained event
  snapshot and validates worker claims without persistent browser state.
- ``RuntimeTreeProjectionBuilder``:
  builds typed core runtime trees with recursive aggregation policies.
- ``ProgressTreeBuilder``:
  is the thin Qt adapter over the core runtime-tree projection.
- ``ExecutionRuntimeProjection``:
  joins retained events and typed running/queued heartbeat entries into the
  shared subject lifecycle projection.
- ``ZMQServerManagerWidget``:
  renders execution/viewer/generic servers and synchronises live scan results,
  startup observations and active launching-viewer records without another
  endpoint state. A launching row is rebuilt from the current ZMQRuntime viewer
  snapshot, refreshed while that snapshot changes, and removed when the viewer
  is neither launching nor discovered. Presentation and synchronisation are
  methods on this widget, not separate presenter/sync classes.
- ``EndpointShutdownService``:
  generic graceful/force shutdown execution with typed per-endpoint outcomes
  and progress-tracker retirement.

Canonical Tree Path
-------------------

With observed execution topology, the subtree path is:

``subject -> worker -> partition -> step``

A subject is the submitted dataset; a partition is the compiled axis assignment,
which can represent a well in a microscopy pipeline. Queued subjects can have no
children. If execution events arrive without worker topology, the projection
keeps the subject node without inventing worker children. Compilation uses
subject -> compilation entries until execution events begin.

Aggregation Semantics
---------------------

Tree percentages are recursive and policy-driven:

- mean of child percentages for subject and worker node declarations
- explicit percentages for partition, step and compilation declarations

``RuntimeTreeProjectionBuilder`` uses these registered node declarations;
subject finalisation also incorporates the shared lifecycle projection.

Refresh/State Preservation
--------------------------

The session's execution client (``ZMQClientService``, shared with Plate
Manager) is the sole subscriber that registers progress events. The browser
observes accepted registry mutations, marshals the notification through a queued
Qt signal, and coalesces redraws at the interval declared by
``ProgressUIConfig``. Server scans independently supply the current typed
running/queued heartbeat entries. Expansion/selection preservation is delegated
to the generic browser base.

Server scans and startup events both produce a new
``EndpointObservationSnapshot`` through the generic browser's single commit
boundary. One snapshot emission updates the server tree and the dedicated
right-hand endpoint indicator and refreshes the contextual compile action. The
action projects the current endpoint phase without retaining a connection flag.
The central status text remains available for
workflow messages. Startup callbacks only commit
observations and request a scan; they do not update any of those projections
directly. When the configured endpoint is absent from the snapshot, its browser
row disappears and the endpoint indicator reports that it is not connected.

Primary Modules
---------------

- ``external/arraypipe/src/arraypipe/qt/widgets/shared/zmq_server_manager.py``
- ``external/arraypipe/src/arraypipe/progress/runtime_tree.py``
- ``external/arraypipe/src/arraypipe/progress/runtime_tree_nodes.py``
- ``external/arraypipe/src/arraypipe/progress/execution_runtime_projection.py``
- ``external/arraypipe/src/arraypipe/session/execution_client.py``
- ``external/formbridge/src/formbridge/services/zmq_server_scan_service.py``
- ``external/formbridge/src/formbridge/services/coalesced_scan_requests.py``
- ``external/pyqt-reactive/src/pyqt_reactive/widgets/shared/zmq_server_browser_widget.py``
- ``external/zmqruntime/src/zmqruntime/shutdown.py``

See Also
--------

- :doc:`batch_workflow_service`
- :doc:`progress_runtime_projection_system`
