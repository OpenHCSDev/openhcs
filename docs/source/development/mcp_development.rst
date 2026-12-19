MCP Development Workflow
========================

OpenHCS exposes agent functionality through an MCP stdio server. Stdio servers
are launched and owned by the MCP client, so editing the running server's Python
source does not hot-reload that process. A running OpenHCS MCP process therefore
must fail fast when its loaded source becomes stale, while developers use an
explicit restart workflow for active MCP changes.

Recommended Modes
-----------------

Use two separate modes during development:

* Use a stable installed OpenHCS MCP server as the Codex control plane. This
  can be an editable install from a stable worktree, but it should not be the
  checkout being actively edited. Grant permitted path access to the working
  checkout through ``OPENHCS_AGENT_READ_ROOTS`` and ``OPENHCS_AGENT_WRITE_ROOTS``;
  these roots do not change the server's imported installation.
* Use a separate active-checkout MCP process when editing ``openhcs/mcp`` or
  ``openhcs/agent``. Restart that MCP client/process after source edits before
  relying on non-health tools.
* For active development and testing, prefer ``openhcs-mcp-dev`` or
  ``python -m openhcs.mcp.dev_client`` with ``--no-resident``. This starts a
  fresh stdio MCP server using the active application's import authority for
  each one-shot command, calls tools through the MCP protocol, prints the
  command's compact renderer (or JSON when requested), and closes the subprocess.
  With the same flag, ``shell`` keeps one initialized child for a multi-command
  session. Without the flag, the CLI defaults to resident socket-server reuse;
  restarting only the client does not establish a fresh server. Neither mode
  depends on Codex refreshing its attached MCP process.
  The client incrementally assembles newline-framed JSON responses, so an
  explicitly requested large but bounded projection, such as a complete widget
  tree, is not constrained by Python's stream separator limit.

The OpenHCS MCP server intentionally keeps ``openhcs_health_check`` callable
when the source is stale. Health reports process identity, source freshness, and
the stale source paths. All normal tools return a structured
``mcp_server_stale`` error until the process is restarted.

UI attachment checks the declared application identity, OpenHCS version and
bridge protocol. Matching declarations do not establish identical checkout
paths or source bytes. If a UI command reports an endpoint
application or protocol mismatch, restart the MCP process from the same
installed OpenHCS environment as the desktop application. Do not reuse a
descriptor from another checkout or weaken the compatibility check.

For ``selected-workflow --wait``, the development client captures the current
``datasets.state`` revision before dispatch, waits once for the returned UI
operation receipt, and then re-reads ``datasets.state`` as the running UI
publishes session events (waiting on ``ui_session_events`` between reads rather
than sleeping). The receipt establishes that the Qt mutation completed. Compile
and run require a later state revision with the requested workflow's terminal
row, which prevents a row from an earlier operation from satisfying the new
wait. Initialization is idempotent: after the receipt, an already-initialized
terminal row is sufficient even when the revision does not change. Each
``DatasetWorkflowOperation`` subclass owns that terminal-state policy.

Codex Config Shape
------------------

For local Codex stdio use, prefer an ``exec`` command and short control
timeouts:

.. code-block:: toml

   [mcp_servers.openhcs-dev]
   command = "bash"
   args = ["-lc", "cd /path/to/stable-openhcs && exec .venv/bin/python -m openhcs.mcp"]
   startup_timeout_sec = 5
   tool_timeout_sec = 10

   [mcp_servers.openhcs-dev.env]
   OPENHCS_AGENT_READ_ROOTS = "/path/to/active-openhcs:/tmp"
   OPENHCS_AGENT_WRITE_ROOTS = "/path/to/active-openhcs/mcp_outputs:/tmp"
   XDG_RUNTIME_DIR = "/run/user/1000"

The ``exec`` form makes the Python MCP process the child process observed by
the client instead of leaving an extra shell wrapper. Short timeouts prevent a
broken UI/viewer/runtime control path from becoming a long Codex wait.

Fresh Current-Checkout Client
-----------------------------

Source the active checkout environment, then call the dev client directly:

.. code-block:: bash

   cd /path/to/active-openhcs
   . .venv/bin/activate
   python -m openhcs.mcp.dev_client --no-resident health
   python -m openhcs.mcp.dev_client --no-resident tools
   python -m openhcs.mcp.dev_client --no-resident knowledge
   python -m openhcs.mcp.dev_client --no-resident authoring-context first_use
   python -m openhcs.mcp.dev_client --no-resident knowledge-document openhcs_architecture_quick_start --max-chars 4000
   python -m openhcs.mcp.dev_client --no-resident knowledge-search "viewer"
   python -m openhcs.mcp.dev_client --no-resident ui-smoke --allow-error-payloads
   python -m openhcs.mcp.dev_client --no-resident selected-workflow initialize_datasets
   python -m openhcs.mcp.dev_client --no-resident widget-tree datasets
   python -m openhcs.mcp.dev_client --no-resident window-snapshot main_window --output-dir-path /tmp/openhcs-ui-evidence
   python -m openhcs.mcp.dev_client --no-resident viewer-payloads 5565 --include-shape-payloads
   python -m openhcs.mcp.dev_client --no-resident viewer-rois 5565 ROI_ROUTE --max-rois 100 --max-examples 10
   python -m openhcs.mcp.dev_client --no-resident isolate-viewer 5565 IMAGE_ROUTE ROI_ROUTE --selected-route-key ROI_ROUTE --axis-index well=0

The development client uses the ``full`` local surface by default. Pass
``--surface desktop``, ``core``, or ``authoring`` before the command when testing
an installed-client projection. When ``OPENHCS_UI_BRIDGE_DESCRIPTOR`` or
``OPENHCS_UI_BRIDGE_DESCRIPTOR_DIR`` selects a desktop bridge, the development
client forwards that selector to its fresh MCP child. An explicit descriptor
directory remains authoritative and does not fall back to process discovery.

For an isolated desktop configuration, set ``OPENHCS_UI_CONFIG_CACHE_FILE`` to
the same absolute cache path used by that GUI. The development client forwards
this override to its MCP child using the active application's declared cache
variable. ArrayPipe's ``_ui_config_cache_file_path()`` resolves the same key,
so function discovery reads the same configured execution endpoint. The bridge
descriptor selects the UI connection; it does not also select the execution server. When
no cache override is set, the normal desktop configuration path remains in use.

Each command is validated against the selected declaration-derived surface
before a one-shot MCP child starts and before a persistent session dispatches
the call. If the selected surface excludes the tool, the client exits with the
registered profiles that include it.

``window-snapshot`` renders the requested Qt window without sampling unrelated
desktop pixels. ``--output-dir-path`` selects the evidence directory through
the same typed request field used by the MCP capability; the response reports
the PNG path, dimensions, byte size, and SHA-256.

Persistent Current-Checkout Session
-----------------------------------

Use one initialized server when evaluating several commands without paying the
cold-start cost each time:

.. code-block:: bash

   openhcs-mcp-dev --no-resident shell
   openhcs-mcp-dev> health
   openhcs-mcp-dev> knowledge-search "source bindings"
   openhcs-mcp-dev> ui-status --timeout-ms 2000
   openhcs-mcp-dev> quit

Redirected input is a non-interactive batch, and repeated ``--command`` options
provide the same behavior without a temporary file:

.. code-block:: bash

   openhcs-mcp-dev --no-resident shell < mcp-smoke-commands.txt
   openhcs-mcp-dev --no-resident shell --command health --command 'knowledge-search "viewer"'

Blank lines and full-line ``#`` comments are ignored. A fragment such as
``document#section`` remains part of the command. Use ``--stop-on-error`` when a
batch must stop at its first failed command. The persistent process deliberately
retains the stale-source guard: exit and restart the shell after editing watched
OpenHCS source.

Use ``--timeout-seconds`` to request an MCP transport-inactivity interval. The
command applies the larger of this value and its declared default, so the option
can extend but not shorten that command's floor. Shell mode supplies a default
for entered commands; an option on an entered command replaces that value before
the floor is applied. Standard progress notifications matching the active
request's token renew this deadline; unrelated messages do not. A cold endpoint
catalogue can therefore take longer than the interval while reporting that
progress. Silence still fails within the effective interval.
Operation-owned maximum durations remain separate and are not extended by MCP
progress. UI and viewer tools also use bounded OpenHCS control timeouts derived
from their connection declarations. Their default and maximum control budget is
currently five seconds; ``--timeout-ms`` can request a shorter budget, as in the
example above. A broken bridge or stale viewer therefore fails within a
declared bound instead of blocking the development loop.

Headless compile and execution submissions apply ``submit_timeout_ms`` as one
budget across execution-server startup, progress registration, task
serialisation, and the control request. Startup progress can refresh the
server's inactivity deadline, but it cannot extend this submission budget.
Synchronous request serialization is checked after it returns, not interrupted
at the deadline. The default comes from
``OpenHCSZMQConfig.execution_submission_timeout_ms`` and is intentionally longer
than the short status/stop control budget. If the budget expires before the
execute request is sent, the tool reports that known outcome. A timeout after
the request is sent remains an unknown outcome; poll server status before
retrying.

Headless MCP is an OpenHCS session with no renderer: the same
``SessionOperation`` classes the GUI binds to its buttons are the MCP tools
(``openhcs_add_datasets``, ``openhcs_set_dataset_pipeline``,
``openhcs_initialize_datasets``, ``openhcs_compile_datasets``,
``openhcs_run_datasets``, ``openhcs_stop_execution``). Each returns the
``event_sequence`` it started at; ``openhcs_session_events`` waits for the
events after it and ``openhcs_session_datasets`` reads the dataset rows. A
timeout does not prove that a run stopped.
The optional ``runtime_observation_export_path`` on ``openhcs_run_datasets``
is checked against agent writable roots and must not already exist.
It is carried by the shared typed auxiliary execution declaration; the MCP
server does not maintain a second observation transport key or job lifecycle.
The optional ``runtime_observation_export_scope`` uses that declaration's
``values`` default or ``outcomes`` for per-axis status without collecting value
observations for that export. Compiled parent-side consumers can independently
require runtime array retention and transfer. An ``outcomes`` request without an
export path is rejected before submission.

The knowledge commands call the same MCP tools exposed to agents:

* ``knowledge`` calls ``openhcs_list_knowledge_documents``.
* ``knowledge-document`` calls ``openhcs_get_knowledge_document`` and accepts an
  optional ``--section-id`` plus ``--max-chars`` bound.
* ``knowledge-search`` calls ``openhcs_search_knowledge``.

The server serves the active application's allowlisted documentation through
``arraypipe.agent.services.knowledge_base_service``: repository files in an
explicit checkout or packaged resources in an installed distribution. Clients
pass document ids, not arbitrary filesystem paths.

What Not To Do
--------------

Do not rely on Python module reload for MCP server changes. FastMCP has already
registered tool function objects and the OpenHCS agent context has already been
constructed.

Do not wrap stdio with file watchers that print status to stdout. Stdio stdout
is the MCP JSON-RPC channel; logs and watcher messages belong on stderr. The
OpenHCS stdio transport reserves that channel before server construction and
routes ordinary Python and native descriptor-1 output to stderr for the whole
process lifetime. Do not reintroduce per-service redirect guards: they cannot
contain delayed imports or background work and would duplicate transport
ownership.
The installed stdio entrypoint suppresses routine INFO logging so client logs
stay readable; set ``OPENHCS_MCP_VERBOSE=1`` while diagnosing server startup to
restore it. For declared long-running tools, verbose mode also writes a delayed
thread-stack diagnostic to stderr if the invocation remains active. Check that
diagnostic when progress continues but the tool does not return.
