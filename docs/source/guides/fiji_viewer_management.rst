Fiji streaming
==============

Fiji streaming uses the same compiled streaming boundary as Napari, with an
OpenHCS Fiji adapter and a detached Fiji/ImageJ viewer process.

Setup
-----

Install ``openhcs[gui,fiji]`` or ``openhcs[gui,viz]`` and verify that the
PyImageJ/Java environment can start independently. In the Pipeline Editor,
open the step's **Code** view, set its typed ``fiji_streaming_config`` and apply
the declaration, then compile before running. The per-viewer configuration is
hidden from the generated form; ``streaming_defaults`` owns shared enablement,
partition, lifetime, and transport defaults.

PolyStore's ``FIJI_IMAGEJ_RUNTIME`` declaration owns the Fiji endpoint and
managed Java compatibility requirement. OpenHCS initializes Fiji through that
declaration before any JVM starts in the detached viewer process. Do not start
another JVM in that process or duplicate its Java constraint in application
configuration.

OpenHCS compiles component order and display metadata into the stream plan. The
viewer adapter constructs ImageJ-compatible displays from the typed payload; a
pipeline declaration does not launch Fiji directly and should not embed a ZMQ
port or hand-built wire message.

Lifecycle
---------

ZMQRuntime owns generic readiness checks, control messages, acknowledgments, and
process management. OpenHCS owns the Fiji entry point, ImageJ conversion, macro
integration, and viewer-specific presentation. PolyStore owns selection of the
compatible ImageJ runtime and controlled gateway/JVM shutdown. The OpenHCS
server delegates that shutdown after stopping its ZMQ transport, so Python
interpreter finalization is not a second resource-lifecycle authority.
Persistent viewers may be reused only after the control protocol confirms that
the bound process is compatible.

Settlement and inspection boundary
----------------------------------

Fiji participates in the same typed settlement control contract as Napari.
Incoming payloads are copied from shared memory and queued through a debounced
batch dispatcher, and ``SETTLE`` reports ``ViewerSettleProgress`` across
pending, active, completed, and failed native display batches rather than
Napari's queue of deferred Qt layer-route updates. ``CLEAR_STATE`` resets
terminal settlement state before a new persistent-viewer run once no display
work is pending or active. This provides one common execution/lifecycle
protocol without pretending the two viewer implementations have the same
internal update model.

Fiji does **not** currently provide Napari-style live viewer-state or payload
projection. ``STATE`` and ``PAYLOADS`` control requests return explicit errors
until a Fiji state projector exists. Inspection clients therefore cannot query
Fiji layers, axes, labels, payload arrays, or payload summaries through those
controls. This is a declared capability boundary, not a port/readiness failure;
do not retry it as transport recovery or infer viewer state from window titles.

Fiji macro execution, display construction, readiness, clear-state control, and
process lifecycle remain separate supported surfaces. Use Napari when automated
post-render layer/payload evidence is required.

For shared behavior, see :doc:`viewer_management` and
:doc:`../architecture/streaming_boundary_and_wrappers`.
