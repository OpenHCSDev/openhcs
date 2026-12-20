Troubleshooting and FAQ
=======================

Plate does not initialize
-------------------------

Confirm that the selected directory is the plate root and contains the metadata
or filename layout expected by a registered microscope handler. Read the first
initialization error in the log; later disabled buttons are consequences.

Pipeline does not compile
-------------------------

Compilation intentionally stops before execution when a source, component,
callable, artifact, memory, or output declaration cannot be satisfied. Open the
named step and correct the first error. Recompile after changing configuration.

No GPU functions appear
-----------------------

GPU functions require the relevant optional dependencies and compatible device
runtime. ``openhcs --no-gpu`` and ``OPENHCS_CPU_ONLY=true`` deliberately hide
GPU-backed declarations. Do not install the GPU extra on an unsupported system.

Viewer does not open
--------------------

Verify that the viewer extra is installed, the step's streaming configuration
is enabled, and compilation succeeded. Check the detached viewer log for
dependency, port/readiness, Java/ImageJ, or Qt errors.

Execution server is unavailable
-------------------------------

Plate Manager's compilation control can read **Connect** or **Connecting…**
while the endpoint is unavailable or starting. Select **Connect** when offered,
wait for readiness, then compile the selected plate. **Run** also requires a
compiled selection and an endpoint accepting work.

Use the server browser/status surface to distinguish connection, readiness, and
execution failure. Record the server endpoint and execution identifier, then
inspect both client and server logs. Restarting may restore availability but
does not diagnose an incompatible protocol or invalid payload.

For a locally launched server that fails before becoming ready, look for its
``.startup.jsonl`` journal beside the server log in the configured OpenHCS log
directory. If present, its last complete entry identifies the last reported
startup phase. The client removes the journal after observing the ready handshake.

When the UI observes an execution-server version mismatch, including a missing
declared version, it offers replacement once current work is idle. Accepting
first captures the session and edit history, then requests endpoint replacement
and a session-aware UI restart. Capture, replacement, or relaunch can fail;
read the reported outcome and verify the restored session after restart.
Cancelling does not request replacement or UI restart.

An MCP/UI bridge mismatch is a separate process-boundary error. Restart the MCP
client and OpenHCS from the same installed OpenHCS environment. The bridge
rejects incompatible declared application identities, versions, or protocols
before UI dispatch. Those checks compare declarations, not source-directory
contents.

An attached MCP client can request the main window's **Restart OpenHCS and
restore session** action once initialisation, compilation and execution have
finished. It saves the plate declarations and edit history before relaunching.
An accepted action is not proof that restoration completed: rediscover the new
UI bridge and check the restored session after restart.

Check the restored plate paths and initialization state. Use Plate Manager code
mode to correct an unavailable local directory, then initialize the plate
explicitly. The saved restart request is consumed before restoration begins;
if recovery fails, read the reported recovery-file location rather than assuming
the session was restored.

For a headless MCP submission timeout, read the reported outcome before
retrying. One submission budget covers connection, progress registration,
pipeline serialisation, and the remaining request/reply wait. If preparation
expires, the client reports that no execute request was sent; increase
``submit_timeout_ms`` before retrying that case. If the request was sent but no
reply arrived, inspect execution status first because the server may have
accepted it.

Function selector is still loading
----------------------------------

The function catalogue is supplied by the execution server, which may need to
import optional processing libraries the first time it starts. After the main
window appears, OpenHCS starts or attaches to the configured server and prewarms
the catalogue used by both the selector and local MCP authoring tools. The
selector loads through an asynchronous shared request and reports pending or
endpoint-error state in its status line. Inspect that error and the
execution-server log rather than repeatedly reopening the selector. A request
without matching progress or a response can reach its inactivity timeout. When
using the MCP development client, matching standard progress renews that window;
``--timeout-seconds`` is subject to the command's minimum and is not a limit on
the catalogue's total build time. The server's normal shutdown path requests
cancellation and joins its owned catalogue-preparation thread before releasing
prepared registry state. Closing the selector is not that shutdown path.

The local MCP session captures the saved execution endpoint when its context
is created. After changing the desktop execution host, port, or transport,
restart the MCP client so its newly launched local server uses the new saved
configuration.

If a function registered through MCP is missing, confirm that the MCP client
and desktop use the same execution endpoint, then reopen the selector. Each
opening requests current server membership. For isolated development sessions,
set ``OPENHCS_UI_CONFIG_CACHE_FILE`` to the same absolute path in both launch
environments. It selects the saved UI configuration containing the execution
endpoint; selecting a UI bridge descriptor alone does not select that endpoint.

Where are outputs?
------------------

Explicit export contracts request persistence. The compiler can also select
automatic materialisation for terminal artifacts such as object labels.
``materialize_runtime_artifacts=False`` disables the global automatic-persistence
policy, not explicit exports. Persistence is selected per step: an explicit
artifact-output contract can keep that step persistent even with the flag off.
Inspect the resolved configuration, compiled materialisation plans and output-plate
inventory rather than assuming every intermediate main-flow value is a file.

For developer diagnosis, see
:doc:`../development/pipeline_debugging_guide`.
