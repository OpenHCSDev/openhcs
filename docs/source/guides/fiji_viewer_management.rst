Fiji streaming
==============

Fiji streaming uses typed viewer payloads, an OpenHCS Fiji adapter, and a
detached Fiji/ImageJ viewer process.

Setup
-----

Install ``openhcs[gui,fiji]`` or ``openhcs[gui,viz]`` and verify that the
PyImageJ/Java environment can start independently. Edit the step declaration as
described in :doc:`../user_guide/code_ui_editing`, set its typed
``fiji_streaming_config``, and compile before running. ``streaming_defaults``
owns shared enablement, partition, lifetime, and transport defaults.

PolyStore's ``FIJI_IMAGEJ_RUNTIME`` declaration owns the Fiji distribution and
Java compatibility requirement. It configures a fresh managed JVM before
initialization. If a JVM is already active, it checks that JVM and the ImageJ
gateway for compatibility instead. Do not duplicate the Java constraint in
application configuration.

With display enabled, OpenHCS requests interactive ImageJ startup. Its startup
handler retries headless if it receives the exact ``OSError``
``Cannot enable interactive mode``. That branch does not catch initialization
errors wrapped by the runtime policy. A Swing-readiness timeout logs a warning
and continues. Protocol readiness alone does not establish that a Fiji window
is visible.

The viewer payload carries declared component order and display metadata. The
adapter uses that payload to construct ImageJ displays. Configure the step's
typed streaming settings rather than embedding a hand-built wire message in
the pipeline declaration.

Lifecycle
---------

ZMQRuntime supplies transport, heartbeat, per-image acknowledgments, and process
management. ArrayPipe supplies viewer launch/reuse and shared lifecycle control
actions. OpenHCS supplies the Fiji entry point, ImageJ conversion, macro
integration, and display handling. PolyStore owns the ImageJ distribution,
Java compatibility policy, and gateway/JVM shutdown. The Fiji server stops its
transport before delegating ImageJ shutdown to that policy.

Adopting an external viewer checks application compatibility and its
process-launch declaration through the control interface. Cached managed
viewers need a healthy manager record and a matching process-launch
request. A rejected request leaves the existing viewer unchanged; request a
fresh viewer explicitly to replace it. A reachable port alone is not enough.

Settlement and inspection boundary
----------------------------------

Fiji reports display-work progress through the typed settlement control
contract. Transferred image payloads (same-host shared memory or remote
wire-framed array streams) are materialized into local memory before
being queued through a debounced batch dispatcher; direct or non-transfer items
are retained.
An incoming-message success reply means the surviving items were queued, not
that display construction finished. Failed transfer materializations are omitted
from that batch, and the server attempts an error acknowledgment.

``SETTLE`` reports ``ViewerSettleProgress`` for queued and active work, completed
item counts, native work-unit progress, and retained batch failures.
``CLEAR_STATE`` resets terminal settlement state only when no display work is
pending or active. These are processing/lifecycle observations, not an
independent capture of the rendered window.

The current Fiji control family registers shared lifecycle actions and macro
execution, but no ``STATE`` or ``PAYLOADS`` handler. Those requests return an
explicit unsupported-control error. They cannot query Fiji layers, axes,
labels, payload arrays, or payload summaries through that interface. This is a
control-capability boundary, not a port/readiness failure; do not retry it as
transport recovery or infer viewer state from window titles.

Fiji macro execution, display construction, readiness, clear-state control, and
process lifecycle are separate surfaces. Neither a queue acknowledgment nor
settlement progress supplies a layer or payload snapshot.

For shared behavior, see :doc:`viewer_management` and
:doc:`../architecture/streaming_boundary_and_wrappers`.
